module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noam Zeilberger, "A sequent calculus for a semi-associative law", arXiv:1803.10080v3 (LMCS Vol. 15,
Issue 1, 2019, DOI: 10.23638/LMCS-15(1:9)2019), https://arxiv.org/abs/1803.10080. Original paper
copyright (c) 2018-2019 Noam Zeilberger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1803_10080.AdjointCompositions

import Mathlib.Data.List.Basic

/-!
# Lattice Foundations: `ContextFrontier Ω`, Bottom Elements, and Atom-Peeling Reductions

This module develops the lattice foundations for Section 2 of *A sequent calculus for a
semi-associative law*: the fixed-frontier context poset `ContextFrontier Ω` (`F(Y)_Ω`) and its
finiteness, coarsening splits `splitAlongCoarsening`, the bottom elements `0_Ω = Ω` and
`⊥_Ω = φ[0_Ω]` together with the Galois-connection join reduction `A ⊔ B = φ[ψ[A] ⊔ ψ[B]]`
(Lemma 2.9), and the sequent-calculus / maximal-decomposition atom-peeling lemmas that drive the
well-founded recursive construction of Tamari formula and context joins in `ContextJoin.lean`.

## Main declarations

* `ContextFrontier`, `instPartialOrderContextFrontier`,
  `instFintypeContextFrontier`: finite fixed-frontier context poset `F(Y)_Ω`.
* `splitAlongCoarsening`, `flatten_splitAlongCoarsening`,
  `mem_splitAlongCoarsening_ne_nil`, `map_frontier_splitAlongCoarsening`: splitting a context
  into non-empty subcontexts along a coarsening of its composition.
* `botFormulaFrontier`, `botContextFrontier`, `bot_formulaFrontier_eq`,
  `isLUB_toFormula_of_isLUB_maxDecomp`: least elements and formula join reduction from maximal
  decompositions.
* `Formula.maxDecomp_eq_atom_cons`, `ContextLE.atom_cons_iff`,
  `derivable_append_iff_tail_le_maxDecomp_tail`: atom-peeling characterizations of maximal
  decompositions and substitution inequalities.

## Source correspondence

Corresponds to `tamari-lmcs.tex` (`arXiv:1803.10080v3`):
* Lemma 2.9 (equations (2.1), (2.2)): `isLUB_toFormula_of_isLUB_maxDecomp`,
  `bot_formulaFrontier_eq`.
* Equation (2.3): `botContextFrontier`, `botContextFrontier_le`.
* Section 2 (Theorem 2.17 irreducibility / leading-atom decomposition):
  `Formula.maxDecomp_eq_atom_cons`, `ContextLE.atom_cons_iff`,
  `derivable_append_iff_tail_le_maxDecomp_tail`.
-/

@[expose] public section

namespace Papers.arxiv_1803_10080

/-! ### Fixed-frontier context poset `F(Y)_Ω` and finiteness -/

/-- The poset `F(Y)_Ω` of contexts with fixed frontier `Ω`, ordered by `ContextLE`. -/
@[ext]
structure ContextFrontier {α : Type*} (Ω : List α) : Type _ where
  /-- The underlying context. -/
  ctx : Context α
  /-- Proof that the context has frontier `Ω`. -/
  frontier_eq : Context.frontier ctx = Ω
  deriving DecidableEq

/-- Partial order on `ContextFrontier Ω` induced by `ContextLE`. -/
instance instPartialOrderContextFrontier {α : Type*} (Ω : List α) :
    PartialOrder (ContextFrontier Ω) where
  le Γ Θ := ContextLE Γ.ctx Θ.ctx
  le_refl Γ := ContextLE.refl Γ.ctx
  le_trans _ _ _ := ContextLE.trans
  le_antisymm _ _ h₁ h₂ := ContextFrontier.ext (ContextLE.antisymm h₁ h₂)

/-- Unfolding `≤` on `ContextFrontier Ω` to `ContextLE`. -/
theorem contextFrontier_le_iff {α : Type*} {Ω : List α} {Γ Θ : ContextFrontier Ω} :
    Γ ≤ Θ ↔ ContextLE Γ.ctx Θ.ctx := Iff.rfl

/-- Encode a `ContextFrontier Ω` as its composition paired with its component formulas. -/
def contextToSigma {α : Type*} {Ω : List α} (Γ : ContextFrontier Ω) :
    Σ c : ListComp Ω, (i : Fin c.length) → FormulaFrontier (c.blocks[i.1]) :=
  let c : ListComp Ω :=
    { blocks := List.map Formula.frontier Γ.ctx
      blocks_ne_nil := fun b hb ↦ by
        rcases List.mem_map.mp hb with ⟨A, _, rfl⟩
        exact A.frontier_ne_nil
      flatten_blocks := Γ.frontier_eq }
  ⟨c, fun i ↦ ⟨Γ.ctx[i.1]'(by
      have hi : i.1 < c.blocks.length := (ListComp.length_eq c) ▸ i.2
      have hlen : c.blocks.length = Γ.ctx.length := List.length_map _
      exact hlen ▸ hi),
    by simp [c]⟩⟩

private def sigmaToContext {α : Type*} {Ω : List α}
    (x : Σ c : ListComp Ω, (i : Fin c.length) → FormulaFrontier (c.blocks[i.1])) :
    ContextFrontier Ω :=
  ⟨List.ofFn (fun i : Fin x.1.length ↦ (x.2 i).1), by
    have hmap : List.map Formula.frontier (List.ofFn fun i : Fin x.1.length ↦ (x.2 i).1) =
        x.1.blocks := by
      apply List.ext_getElem
      · rw [List.length_map, List.length_ofFn, ListComp.length_eq]
      · intro i h₁ h₂
        simp only [List.getElem_map, List.getElem_ofFn]
        exact (x.2 ⟨i, by rw [ListComp.length_eq]; exact h₂⟩).2
    change (List.map Formula.frontier _).flatten = Ω
    rw [hmap, x.1.flatten_blocks]⟩

private theorem sigmaToContext_contextToSigma {α : Type*} {Ω : List α} (Γ : ContextFrontier Ω) :
    sigmaToContext (contextToSigma Γ) = Γ := by
  ext1
  apply List.ext_getElem
  · rw [show (sigmaToContext (contextToSigma Γ)).ctx =
        List.ofFn (fun i : Fin (contextToSigma Γ).1.length ↦ ((contextToSigma Γ).2 i).1) from rfl,
      List.length_ofFn, ListComp.length_eq]
    simp [contextToSigma]
  · intro i h₁ h₂
    simp [sigmaToContext, contextToSigma]

theorem contextToSigma_injective {α : Type*} {Ω : List α} :
    Function.Injective (contextToSigma (α := α) (Ω := Ω)) :=
  fun _ _ h ↦ by
    have := congrArg sigmaToContext h
    simpa [sigmaToContext_contextToSigma] using this

/-- Finiteness of `ContextFrontier Ω` via its injection into the finite sigma type of
compositions paired with `FormulaFrontier` factors. -/
noncomputable instance instFintypeContextFrontier {α : Type*} (Ω : List α) :
    Fintype (ContextFrontier Ω) :=
  Fintype.ofInjective contextToSigma contextToSigma_injective

/-! ### Splitting contexts along coarsenings of their compositions -/

/-- Split a context `Γ` into consecutive subcontexts `(Γ₁, ..., Γₖ)` whose block sizes are given
by a coarsening `b : ListComp (ListComp.ofContext Γ).blocks`. -/
def splitAlongCoarsening {α : Type*} (Γ : Context α)
    (b : ListComp (ListComp.ofContext Γ).blocks) : List (Context α) :=
  Γ.splitWrtComposition
    (ListComp.castComposition
      (by rw [ListComp.blocks_ofContext, List.length_map] :
        (ListComp.ofContext Γ).blocks.length = Γ.length)
      b.toComposition)

theorem flatten_splitAlongCoarsening {α : Type*} (Γ : Context α)
    (b : ListComp (ListComp.ofContext Γ).blocks) :
    (splitAlongCoarsening Γ b).flatten = Γ := by
  dsimp [splitAlongCoarsening]
  exact List.flatten_splitWrtComposition Γ _

theorem mem_splitAlongCoarsening_ne_nil {α : Type*} (Γ : Context α)
    (b : ListComp (ListComp.ofContext Γ).blocks) :
    ∀ Δ ∈ splitAlongCoarsening Γ b, Δ ≠ [] := by
  intro Δ hΔ
  let c' := ListComp.castComposition
    (by rw [ListComp.blocks_ofContext, List.length_map] :
      (ListComp.ofContext Γ).blocks.length = Γ.length)
    b.toComposition
  have hmem : Δ.length ∈ (Γ.splitWrtComposition c').map List.length :=
    List.mem_map_of_mem hΔ
  rw [List.map_length_splitWrtComposition] at hmem
  exact List.length_pos_iff.mp (c'.blocks_pos hmem)

theorem map_frontier_splitAlongCoarsening {α : Type*} (Γ : Context α)
    (b : ListComp (ListComp.ofContext Γ).blocks) :
    (splitAlongCoarsening Γ b).map Context.frontier =
      (ListComp.comp (ListComp.ofContext Γ) b).blocks := by
  let c' := ListComp.castComposition
    (by rw [ListComp.blocks_ofContext, List.length_map] :
      (ListComp.ofContext Γ).blocks.length = Γ.length)
    b.toComposition
  change (Γ.splitWrtComposition c').map Context.frontier = b.blocks.map List.flatten
  have hmap : ((Γ.splitWrtComposition c').map (List.map Formula.frontier)).flatten =
      (ListComp.ofContext Γ).blocks := by
    rw [← List.map_flatten, List.flatten_splitWrtComposition, ListComp.blocks_ofContext]
  have hlen : ((Γ.splitWrtComposition c').map (List.map Formula.frontier)).map List.length =
      c'.blocks := by
    rw [List.map_map]
    simpa [Function.comp_def, List.length_map] using List.map_length_splitWrtComposition Γ c'
  have hsplit : ((Γ.splitWrtComposition c').map (List.map Formula.frontier)) = b.blocks := by
    have hfl_len :
        ((Γ.splitWrtComposition c').map (List.map Formula.frontier)).flatten.length =
          (ListComp.ofContext Γ).blocks.length := by rw [hmap]
    have hs := List.splitWrtComposition_flatten
      ((Γ.splitWrtComposition c').map (List.map Formula.frontier))
      (c := ListComp.castComposition hfl_len.symm (b.toComposition)) hlen
    have hcast_eq :
        ∀ {ls₁ ls₂ : List (List α)} (h : ls₁ = ls₂) (h1 : ls₂.length = ls₁.length)
          (k : Composition ls₂.length),
        ls₁.splitWrtComposition (ListComp.castComposition h1 k) = ls₂.splitWrtComposition k := by
      rintro _ _ rfl _ ⟨blocks, hpos, hsum⟩
      rfl
    have hfl_eq := hcast_eq hmap hfl_len.symm b.toComposition
    have hsplit_b : (ListComp.ofContext Γ).blocks.splitWrtComposition b.toComposition = b.blocks :=
      congrArg ListComp.blocks (ListComp.ofComposition_toComposition b)
    rw [hfl_eq, hsplit_b] at hs
    exact hs.symm
  calc
    (Γ.splitWrtComposition c').map Context.frontier
        = ((Γ.splitWrtComposition c').map (List.map Formula.frontier)).map List.flatten := by
          rw [List.map_map]; rfl
    _ = b.blocks.map List.flatten := congrArg (List.map List.flatten) hsplit

/-! ### Bottom elements and formula join reduction -/

/-- The least formula with fixed non-empty frontier `Ω` is the left comb `φ[Ω]`. -/
def botFormulaFrontier {α : Type*} {Ω : List α} (hΩ : Ω ≠ []) : FormulaFrontier Ω :=
  ⟨Context.toFormula (Context.ofAtoms Ω) (fun h ↦ hΩ (by
    have := congrArg List.length h
    rw [Context.length_ofAtoms] at this
    exact List.eq_nil_of_length_eq_zero this)), by simp⟩

theorem botFormulaFrontier_le {α : Type*} {Ω : List α} (hΩ : Ω ≠ [])
    (A : FormulaFrontier Ω) : botFormulaFrontier hΩ ≤ A :=
  leftComb_le_of_frontier_eq hΩ A.2

/-- The least context with fixed frontier `Ω` is the atomic context `Context.ofAtoms Ω`. -/
def botContextFrontier {α : Type*} (Ω : List α) : ContextFrontier Ω :=
  ⟨Context.ofAtoms Ω, by simp⟩

theorem botContextFrontier_le {α : Type*} (Ω : List α) (Θ : ContextFrontier Ω) :
    botContextFrontier Ω ≤ Θ := by
  change ContextLE (Context.ofAtoms Ω) Θ.ctx
  have h := contextLE_ofAtoms_frontier Θ.ctx
  rwa [Θ.frontier_eq] at h

/-- Least formula with frontier `Ω` expressed as left-associated atomic context: `⊥_Ω = φ[0_Ω]`. -/
theorem bot_formulaFrontier_eq {α : Type*} {Ω : List α} (hΩ : Ω ≠ []) :
    (botFormulaFrontier hΩ).1 =
      Context.toFormula (botContextFrontier Ω).ctx
        (fun h ↦ hΩ (by
          have := congrArg List.length h
          change (Context.ofAtoms Ω).length = [].length at this
          rw [Context.length_ofAtoms] at this
          exact List.eq_nil_of_length_eq_zero this)) :=
  rfl

/-- If `ψ[A]` and `ψ[B]` have a least upper bound `M` in `ContextFrontier Ω` (with non-empty
frontier `Ω`), then `φ[M]` is the least upper bound of `A` and `B` in `FormulaFrontier Ω`. -/
theorem isLUB_toFormula_of_isLUB_maxDecomp {α : Type*} {Ω : List α} (hΩ : Ω ≠ [])
    (A B : FormulaFrontier Ω) (M : ContextFrontier Ω)
    (hM : IsLUB { (⟨A.1.maxDecomp, by simp [A.2]⟩ : ContextFrontier Ω),
                  ⟨B.1.maxDecomp, by simp [B.2]⟩ } M) :
    IsLUB {A, B} (⟨Context.toFormula M.ctx (by
      intro hnil
      have hfr := M.frontier_eq
      rw [hnil, Context.frontier_nil] at hfr
      exact hΩ hfr.symm), by simp [M.frontier_eq]⟩ : FormulaFrontier Ω) := by
  have hM_ne : M.ctx ≠ [] := by
    intro hnil
    have hfr := M.frontier_eq
    rw [hnil, Context.frontier_nil] at hfr
    exact hΩ hfr.symm
  constructor
  · intro X hX
    rcases hX with hXA | hXB
    · rw [hXA]
      have hle : (⟨A.1.maxDecomp, by simp [A.2]⟩ : ContextFrontier Ω) ≤ M :=
        hM.1 (Set.mem_insert _ _)
      have hadj : maxDecompNC A.1 ≤ ⟨M.ctx, hM_ne⟩ := hle
      exact (adjoint_maxDecomp_toFormula A.1 ⟨M.ctx, hM_ne⟩).mp hadj
    · rw [Set.mem_singleton_iff] at hXB
      rw [hXB]
      have hle : (⟨B.1.maxDecomp, by simp [B.2]⟩ : ContextFrontier Ω) ≤ M :=
        hM.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have hadj : maxDecompNC B.1 ≤ ⟨M.ctx, hM_ne⟩ := hle
      exact (adjoint_maxDecomp_toFormula B.1 ⟨M.ctx, hM_ne⟩).mp hadj
  · intro C hC
    have hCA : A ≤ C := hC (Set.mem_insert _ _)
    have hCB : B ≤ C := hC (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hA_le : (⟨A.1.maxDecomp, by simp [A.2]⟩ : ContextFrontier Ω) ≤
        ⟨C.1.maxDecomp, by simp [C.2]⟩ := Formula.maxDecomp_mono hCA
    have hB_le : (⟨B.1.maxDecomp, by simp [B.2]⟩ : ContextFrontier Ω) ≤
        ⟨C.1.maxDecomp, by simp [C.2]⟩ := Formula.maxDecomp_mono hCB
    have hM_le : M ≤ ⟨C.1.maxDecomp, by simp [C.2]⟩ := by
      apply hM.2
      rintro X (rfl | rfl)
      · exact hA_le
      · exact hB_le
    have hφ : toFormulaNC ⟨M.ctx, hM_ne⟩ ≤ toFormulaNC (maxDecompNC C.1) :=
      toFormulaNC_mono hM_le
    rw [toFormulaNC_eq, toFormulaNC_eq] at hφ
    have hctx : (maxDecompNC C.1).ctx = C.1.maxDecomp := ctx_maxDecompNC C.1
    have hcongr : ∀ {L₁ L₂ : Context α} (h : L₁ = L₂) (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []),
        Context.toFormula L₁ h₁ = Context.toFormula L₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    rw [hcongr hctx (maxDecompNC C.1).ne_nil C.1.maxDecomp_ne_nil,
      Formula.toFormula_maxDecomp] at hφ
    exact hφ

/-! ### Atom-peeling and maximal-decomposition reductions -/

/-- If `A : Formula α` has frontier `p :: Ω_rest`, then its maximal decomposition `ψ[A]` begins
with `Formula.atom p` and its tail has frontier `Ω_rest`. -/
theorem Formula.maxDecomp_eq_atom_cons {α : Type*} {A : Formula α} {p : α} {Ω_rest : List α}
    (hA : A.frontier = p :: Ω_rest) :
    A.maxDecomp = Formula.atom p :: A.maxDecomp.tail ∧
      Context.frontier A.maxDecomp.tail = Ω_rest := by
  rcases Context.isIrreducible_and_ne_nil_iff.mp
      ⟨A.isIrreducible_maxDecomp, A.maxDecomp_ne_nil⟩ with ⟨q, Δ, hq⟩
  have hfr : Context.frontier A.maxDecomp = p :: Ω_rest := by
    rw [A.frontier_maxDecomp, hA]
  rw [hq, Context.frontier_cons, Formula.frontier_atom, List.singleton_append,
    List.cons.injEq] at hfr
  rcases hfr with ⟨rfl, hΔ⟩
  simp [hq, hΔ]

/-- Atom-peeling characterization for `ContextLE`: `atom p :: Γ ≤ C :: Δ₂` if and only if `ψ[C]`
begins with `atom p` and `Γ ≤ ψ[C].tail ++ Δ₂`. -/
theorem ContextLE.atom_cons_iff {α : Type*} (p : α) (Γ : Context α) (C : Formula α)
    (Δ₂ : Context α) :
    ContextLE (Formula.atom p :: Γ) (C :: Δ₂) ↔
      C.maxDecomp = Formula.atom p :: C.maxDecomp.tail ∧
        ContextLE Γ (C.maxDecomp.tail ++ Δ₂) := by
  constructor
  · intro h
    rcases ContextLE.iff_cons_right.mp h with ⟨Γ₁, Γ₂, hsplit, hd, h₂⟩
    cases Γ₁ with
    | nil => exact absurd rfl hd.context_ne_nil
    | cons X Γ₁' =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨hX, rfl⟩
      subst hX
      have hCfr : C.frontier = p :: Context.frontier Γ₁' := by
        simpa using hd.frontier_eq.symm
      have hC := (Formula.maxDecomp_eq_atom_cons hCfr).1
      have hmax : ContextLE (Formula.atom p :: Γ₁') C.maxDecomp :=
        C.isMaxDecomp_maxDecomp.2.2 _ (Context.isIrreducible_atom p Γ₁') hd
      rw [hC] at hmax
      rcases ContextLE.iff_cons_right.mp hmax with ⟨U₁, U₂, hU, hdU, hU₂⟩
      have hU₁ : U₁ = [Formula.atom p] :=
        Context.frontier_eq_singleton_iff.mp (by simpa using hdU.frontier_eq)
      subst hU₁
      simp only [List.singleton_append, List.cons.injEq, true_and] at hU
      subst hU
      exact ⟨hC, ContextLE.append hU₂ h₂⟩
  · rintro ⟨hC, h⟩
    have h1 : ContextLE (Formula.atom p :: Γ) (C.maxDecomp ++ Δ₂) := by
      rw [hC, List.cons_append]
      exact ContextLE.cons (TamariLE.refl (Formula.atom p)) h
    have h2 : ContextLE (C.maxDecomp ++ Δ₂) (C :: Δ₂) :=
      ContextLE.append (ContextLE.single C.derivable_maxDecomp) (ContextLE.refl Δ₂)
    exact h1.trans h2

/-- For a non-empty context `X₀` with frontier `p :: W₀`, any context `R`, and any formula `C`,
`X₀ ++ R ⟶ C` if and only if `ψ[C]` begins with `atom p` and
`ψ[φ[X₀]].tail ++ R ≤ ψ[C].tail`. -/
theorem derivable_append_iff_tail_le_maxDecomp_tail {α : Type*}
    {X₀ : Context α} (hX₀ : X₀ ≠ []) {p : α} {W₀ : List α}
    (hfr₀ : Context.frontier X₀ = p :: W₀) (R : Context α) (C : Formula α) :
    Derivable (X₀ ++ R) C ↔
      C.maxDecomp = Formula.atom p :: C.maxDecomp.tail ∧
        ContextLE ((Context.toFormula X₀ hX₀).maxDecomp.tail ++ R) C.maxDecomp.tail := by
  have hXR : X₀ ++ R ≠ [] := List.append_ne_nil_of_left_ne_nil hX₀ R
  have htoF_eq : Context.toFormula (X₀ ++ R) hXR =
      Context.toFormula (Context.toFormula X₀ hX₀ :: R) (List.cons_ne_nil _ _) := by
    rw [Context.toFormula_append_eq_rightAct X₀ R hX₀, Context.toFormula_def]
  have h1 : Derivable (X₀ ++ R) C ↔ Derivable (Context.toFormula X₀ hX₀ :: R) C := by
    rw [derivable_iff_toFormula_le hXR, derivable_iff_toFormula_le (List.cons_ne_nil _ _), htoF_eq]
  have hXmax := (Formula.maxDecomp_eq_atom_cons
    ((Context.frontier_toFormula X₀ hX₀).trans hfr₀)).1
  rw [h1, (Context.toFormula X₀ hX₀).isMaxDecomp_maxDecomp.derivable_cons_iff R C]
  conv_lhs =>
    rw [hXmax, List.cons_append, ← ContextLE.iff_singleton_right, ContextLE.atom_cons_iff,
      List.append_nil]

end Papers.arxiv_1803_10080
