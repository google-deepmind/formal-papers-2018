module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v2 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.ContextJoin

import Mathlib.Data.List.Basic

/-!
# Context and Forest Bounded Lattices and Restricted Adjoint Triples

This module completes Section 2 of *A sequent calculus for a semi-associative law*
(`arXiv:1803.10080v2`), establishing bounded lattice structures on fixed-frontier contexts
`ContextFrontier Ω` (`F(Y)_Ω`) and unlabelled binary-tree forests `TamariForest n` (`F(Y)_{[n]}`),
the order isomorphism `ContextFrontier Ω ≃o TamariForest n`, and the restricted adjoint triples
`ψ_Ω ⊣ φ_Ω ⊣ i_Ω` and `ψ_n ⊣ φ_n ⊣ i_n`.

## Main declarations

* `instOrderBotContextFrontier`, `topContextFrontier`, `instBoundedOrderContextFrontier`,
  `contextMeet`, `instLatticeContextFrontier`: bounded lattice structure on `ContextFrontier Ω`.
* `TamariForest`, `instLatticeTamariForest`, `instBoundedOrderTamariForest`,
  `contextFrontierOrderIsoTamariForest`: forest lattice `F(Y)_{[n]}` and order isomorphism with
  `ContextFrontier Ω` when `Ω.length = n + 1`.
* `embedSingletonFrontier`, `toFormulaFrontier`, `maxDecompFrontier`,
  `galoisConnection_toFormulaFrontier_embedSingleton`,
  `galoisConnection_maxDecompFrontier_toFormula`,
  `sup_formulaFrontier_eq_toFormula_maxDecomp_sup`: restricted adjoint triple on fixed-frontier
  posets and `⊔`-form of `A ⊔ B = φ[ψ[A] ⊔ ψ[B]]`.
* `embedSingletonTree`, `toFormulaForest`, `maxDecompTree`,
  `galoisConnection_toFormulaForest_embedSingletonTree`,
  `galoisConnection_maxDecompTree_toFormulaForest`: restricted adjoint triple between `TamariTree n`
  and `TamariForest n`.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v2`):
* Remark 2.8 & Equation (2.1):
  `galoisConnection_toFormulaFrontier_embedSingleton`,
  `galoisConnection_maxDecompFrontier_toFormula`,
  `sup_formulaFrontier_eq_toFormula_maxDecomp_sup`,
  `galoisConnection_toFormulaForest_embedSingletonTree`,
  `galoisConnection_maxDecompTree_toFormulaForest`.
* Theorem 2.17 (Section 2): `instLatticeContextFrontier`,
  `instBoundedOrderContextFrontier`, `TamariForest`, `instLatticeTamariForest`,
  `instBoundedOrderTamariForest`, `contextFrontierOrderIsoTamariForest`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

section ContextLattice

variable {α : Type*}

/-- `OrderBot` instance on `ContextFrontier Ω` with `⊥ = botContextFrontier Ω = Ω`. -/
instance instOrderBotContextFrontier (Ω : List α) : OrderBot (ContextFrontier Ω) where
  bot := botContextFrontier Ω
  bot_le := botContextFrontier_le Ω

/-- Top element of `ContextFrontier Ω`: `[]` if `Ω = []`, and `[⊤_{Y_Ω}]` if `Ω ≠ []`. -/
noncomputable def topContextFrontier (Ω : List α) : ContextFrontier Ω :=
  match Ω with
  | [] => ⟨[], rfl⟩
  | p :: rest =>
    have : NeZero (p :: rest).length := ⟨by simp⟩
    ⟨[(⊤ : FormulaFrontier (p :: rest)).1], by simp [(⊤ : FormulaFrontier (p :: rest)).2]⟩

/-- Every context in `ContextFrontier Ω` is bounded above by `topContextFrontier Ω`. -/
theorem le_topContextFrontier (Ω : List α) (Γ : ContextFrontier Ω) :
    Γ ≤ topContextFrontier Ω := by
  cases Ω with
  | nil =>
    have hnil : Γ.ctx = [] := Context.frontier_eq_nil_iff.mp Γ.frontier_eq
    change ContextLE Γ.ctx []
    rw [hnil]
    exact ContextLE.nil
  | cons p rest =>
    have : NeZero (p :: rest).length := ⟨by simp⟩
    have hne : Γ.ctx ≠ [] := fun hnil ↦ by
      have h := Γ.frontier_eq
      rw [hnil, Context.frontier_nil] at h
      exact List.cons_ne_nil p rest h.symm
    change ContextLE Γ.ctx [(⊤ : FormulaFrontier (p :: rest)).1]
    rw [ContextLE.iff_singleton_right, derivable_iff_toFormula_le hne]
    exact le_top (a := (⟨Context.toFormula Γ.ctx hne,
      by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩ : FormulaFrontier (p :: rest)))

/-- Bounded order structure on `ContextFrontier Ω` with `⊥ = Ω` and `⊤ = [⊤_{Y_Ω}]`
(or `[]` when `Ω = []`). -/
noncomputable instance instBoundedOrderContextFrontier (Ω : List α) :
    BoundedOrder (ContextFrontier Ω) where
  __ := instOrderBotContextFrontier Ω
  top := topContextFrontier Ω
  le_top := le_topContextFrontier Ω

/-- Binary meet on the finite bounded join-semilattice `ContextFrontier Ω`, defined as the finite
join of all common lower bounds (`Finset.sup`). -/
noncomputable def contextMeet {Ω : List α} (Γ Θ : ContextFrontier Ω) : ContextFrontier Ω := by
  classical
  exact (Finset.univ.filter fun X : ContextFrontier Ω ↦ X ≤ Γ ∧ X ≤ Θ).sup id

/-- Lattice structure on `ContextFrontier Ω` for every frontier `Ω`. -/
noncomputable instance instLatticeContextFrontier (Ω : List α) : Lattice (ContextFrontier Ω) where
  __ := instSemilatticeSupContextFrontier Ω
  inf := contextMeet
  inf_le_left Γ Θ := by
    classical
    unfold contextMeet
    exact Finset.sup_le fun X hX ↦ (Finset.mem_filter.mp hX).2.1
  inf_le_right Γ Θ := by
    classical
    unfold contextMeet
    exact Finset.sup_le fun X hX ↦ (Finset.mem_filter.mp hX).2.2
  le_inf Γ Θ Δ hΔΓ hΔΘ := by
    classical
    unfold contextMeet
    exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ Γ, hΔΓ, hΔΘ⟩)

/-- The poset `F(Y)_{[n]}` of unlabelled binary-tree forests with `n + 1` leaves. -/
abbrev TamariForest (n : ℕ) : Type :=
  ContextFrontier (List.replicate (n + 1) ())

/-- Lattice structure on the poset `TamariForest n` of unlabelled forests with `n + 1` leaves. -/
noncomputable instance instLatticeTamariForest (n : ℕ) : Lattice (TamariForest n) :=
  instLatticeContextFrontier (List.replicate (n + 1) ())

/-- Bounded order structure on `TamariForest n`. -/
noncomputable instance instBoundedOrderTamariForest (n : ℕ) : BoundedOrder (TamariForest n) :=
  instBoundedOrderContextFrontier (List.replicate (n + 1) ())

/-- Relabel an unlabelled context `L : Context Unit` with atoms from a list `W` of matching
frontier length. -/
def relabelContext : (L : Context Unit) → (W : List α) →
    (Context.frontier L).length = W.length →
    { M : Context α // Context.map (fun _ ↦ ()) M = L ∧ Context.frontier M = W }
  | [], [], _ => ⟨[], rfl, rfl⟩
  | [], _ :: _, h => absurd h (by simp)
  | _ :: _, [], h => absurd h (by
      simp only [Context.frontier_cons, List.length_append, Formula.length_frontier,
        List.length_nil]
      omega)
  | A :: L', W, h =>
    have hA : A.toBinaryTree.numNodes + 1 = (W.take (A.size + 1)).length := by
      rw [Formula.numNodes_toBinaryTree, List.length_take]
      simp only [Context.frontier_cons, List.length_append, Formula.length_frontier] at h
      omega
    let A' : Formula α := Formula.labelWith A.toBinaryTree (W.take (A.size + 1)) hA
    have hL' : (Context.frontier L').length = (W.drop (A.size + 1)).length := by
      rw [List.length_drop]
      simp only [Context.frontier_cons, List.length_append, Formula.length_frontier] at h
      omega
    let rest := relabelContext L' (W.drop (A.size + 1)) hL'
    ⟨A' :: rest.1, by
      simp only [Context.map_cons, rest.2.1, List.cons.injEq, and_true]
      apply Formula.eq_of_toBinaryTree_eq_of_frontier_eq
      · rw [Formula.toBinaryTree_map, Formula.toBinaryTree_labelWith]
      · apply List.ext_getElem
        · have hfrA' : A'.frontier.length = A.frontier.length := by
            rw [Formula.frontier_labelWith, List.length_take, Formula.length_frontier]
            simp only [Context.frontier_cons, List.length_append, Formula.length_frontier] at h
            omega
          simp only [Formula.frontier_map, List.length_map, hfrA']
        · intro _ _ _; rfl,
      by rw [Context.frontier_cons, Formula.frontier_labelWith, rest.2.2, List.take_append_drop]⟩

/-- Order isomorphism between `ContextFrontier Ω` (for `Ω` of length `n + 1`) and
`TamariForest n`. -/
def contextFrontierOrderIsoTamariForest {n : ℕ} (Ω : List α) (hΩ : Ω.length = n + 1) :
    ContextFrontier Ω ≃o TamariForest n where
  toFun Γ := ⟨Context.map (fun _ ↦ ()) Γ.ctx, by
    rw [Context.frontier_map, Γ.frontier_eq]
    apply List.ext_getElem
    · simp [hΩ]
    · intro _ _ _; rfl⟩
  invFun Δ :=
    let res := relabelContext Δ.ctx Ω (by rw [Δ.frontier_eq, List.length_replicate, hΩ])
    ⟨res.1, res.2.2⟩
  left_inv Γ := by
    apply ContextFrontier.ext
    apply Context.eq_of_map_eq_of_frontier_eq (σ := fun _ : α ↦ ())
    · exact (relabelContext (Context.map (fun _ ↦ ()) Γ.ctx) Ω _).2.1
    · exact (relabelContext (Context.map (fun _ ↦ ()) Γ.ctx) Ω _).2.2.trans Γ.frontier_eq.symm
  right_inv Δ := by
    apply ContextFrontier.ext
    exact (relabelContext Δ.ctx Ω _).2.1
  map_rel_iff' {Γ Θ} := by
    change ContextLE (Context.map (fun _ ↦ ()) Γ.ctx) (Context.map (fun _ ↦ ()) Θ.ctx) ↔
      ContextLE Γ.ctx Θ.ctx
    rw [ContextLE.iff_frontier_eq_and_map (fun _ : α ↦ ())]
    simp [Γ.frontier_eq, Θ.frontier_eq]

end ContextLattice

/-! ### Restricted adjoint triple on fixed-frontier and unlabelled posets -/

section AdjointTripleFrontier

variable {α : Type*}

/-- Singleton embedding `i_Ω : Y_Ω → F(Y)_Ω` sending `A` to `[A]`. -/
def embedSingletonFrontier {Ω : List α} (A : FormulaFrontier Ω) : ContextFrontier Ω :=
  ⟨[A.1], by simp [A.2]⟩

/-- Left-associated product `φ_Ω : F(Y)_Ω → Y_Ω` for any non-empty frontier `Ω`. -/
def toFormulaFrontier {Ω : List α} (hΩ : Ω ≠ []) (Γ : ContextFrontier Ω) : FormulaFrontier Ω :=
  ⟨Context.toFormula Γ.ctx (fun hnil ↦
      hΩ (by have h := Γ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)),
    by rw [Context.frontier_toFormula, Γ.frontier_eq]⟩

/-- Maximal decomposition `ψ_Ω : Y_Ω → F(Y)_Ω`. -/
def maxDecompFrontier {Ω : List α} (A : FormulaFrontier Ω) : ContextFrontier Ω :=
  ⟨A.1.maxDecomp, by simp [A.2]⟩

/-- Restricted adjunction `φ_Ω ⊣ i_Ω` between `ContextFrontier Ω` and `FormulaFrontier Ω`. -/
theorem galoisConnection_toFormulaFrontier_embedSingleton {Ω : List α} (hΩ : Ω ≠ []) :
    GaloisConnection (toFormulaFrontier hΩ) (embedSingletonFrontier (Ω := Ω)) := fun Γ A ↦
  adjoint_toFormula_singleton ⟨Γ.ctx, fun hnil ↦
    hΩ (by have h := Γ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)⟩ A.1

/-- Restricted adjunction `ψ_Ω ⊣ φ_Ω` between `FormulaFrontier Ω` and `ContextFrontier Ω`. -/
theorem galoisConnection_maxDecompFrontier_toFormula {Ω : List α} (hΩ : Ω ≠ []) :
    GaloisConnection (maxDecompFrontier (Ω := Ω)) (toFormulaFrontier hΩ) := fun A Θ ↦
  adjoint_maxDecomp_toFormula A.1 ⟨Θ.ctx, fun hnil ↦
    hΩ (by have h := Θ.frontier_eq; rw [hnil, Context.frontier_nil] at h; exact h.symm)⟩

/-- Direct formula join equation `A ⊔ B = φ[ψ[A] ⊔ ψ[B]]` in `FormulaFrontier Ω` for
non-empty `Ω`. -/
theorem sup_formulaFrontier_eq_toFormula_maxDecomp_sup {Ω : List α} (hΩ : Ω ≠ [])
    (A B : FormulaFrontier Ω) :
    A ⊔ B = toFormulaFrontier hΩ (maxDecompFrontier A ⊔ maxDecompFrontier B) :=
  isLUB_pair.unique (isLUB_toFormula_of_isLUB_maxDecomp hΩ A B
    (maxDecompFrontier A ⊔ maxDecompFrontier B) isLUB_pair)

/-- Singleton embedding `i_n : Y_n → F(Y)_{[n]}` on unlabelled trees and forests. -/
def embedSingletonTree (n : ℕ) (A : TamariTree n) : TamariForest n :=
  ⟨[A.1], by
    rw [Context.frontier_singleton]
    apply List.ext_getElem
    · simp [A.2]
    · intro _ _ _; rfl⟩

/-- Left-associated product `φ_n : F(Y)_{[n]} → Y_n` on unlabelled forests and trees. -/
def toFormulaForest (n : ℕ) (Γ : TamariForest n) : TamariTree n :=
  let hne : Γ.ctx ≠ [] := fun hnil ↦ by
    have h := Γ.frontier_eq
    rw [hnil, Context.frontier_nil] at h
    have := congrArg List.length h
    simp at this
  ⟨Context.toFormula Γ.ctx hne, by
    have hl := (Context.toFormula Γ.ctx hne).length_frontier
    rw [Context.frontier_toFormula, Γ.frontier_eq, List.length_replicate] at hl
    omega⟩

/-- Maximal decomposition `ψ_n : Y_n → F(Y)_{[n]}` on unlabelled trees and forests. -/
def maxDecompTree (n : ℕ) (A : TamariTree n) : TamariForest n :=
  ⟨A.1.maxDecomp, by
    rw [Formula.frontier_maxDecomp]
    apply List.ext_getElem
    · simp [A.2]
    · intro _ _ _; rfl⟩

/-- Restricted adjunction `φ_n ⊣ i_n` between `TamariForest n` and `TamariTree n`. -/
theorem galoisConnection_toFormulaForest_embedSingletonTree (n : ℕ) :
    GaloisConnection (toFormulaForest n) (embedSingletonTree n) := fun Γ A ↦ by
  have hne : Γ.ctx ≠ [] := fun hnil ↦ by
    have h := Γ.frontier_eq
    rw [hnil, Context.frontier_nil] at h
    have := congrArg List.length h
    simp at this
  exact adjoint_toFormula_singleton ⟨Γ.ctx, hne⟩ A.1

/-- Restricted adjunction `ψ_n ⊣ φ_n` between `TamariTree n` and `TamariForest n`. -/
theorem galoisConnection_maxDecompTree_toFormulaForest (n : ℕ) :
    GaloisConnection (maxDecompTree n) (toFormulaForest n) := fun A Θ ↦ by
  have hne : Θ.ctx ≠ [] := fun hnil ↦ by
    have h := Θ.frontier_eq
    rw [hnil, Context.frontier_nil] at h
    have := congrArg List.length h
    simp at this
  exact adjoint_maxDecomp_toFormula A.1 ⟨Θ.ctx, hne⟩

end AdjointTripleFrontier

end Papers.arxiv_1803_10080
