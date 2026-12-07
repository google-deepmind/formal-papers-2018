module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Gonzalo G. de
   Polavieja, "Algebraic Machine Learning", arXiv:1803.05252 (v2),
   https://arxiv.org/abs/1803.05252. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_1803_05252.Defs

/-!
# Algebraic Machine Learning: Crossing, Reduction, and Atom Redundancy

Formalizes Full Crossing, Sparse Crossing, freest memorizing model, atom-set reduction, dual
atom-set reduction, and atom redundancy results from `arXiv:1803.05252v2` (*Algebraic Machine
Learning* by Fernando Martin-Maroto and Gonzalo G. de Polavieja; pinned to
`main.tex`).

## Main declarations

- Section 1 (Theorem 1): `FullCrossGraphAtom`, `fullCrossGraphStep`, `fullCrossReplacements`,
  `fullCrossReplacementTrace`, `crossingTheorem`.
- Section 2 (Full Crossing & Theorem 6): `FullCrossAtom`, `fullCrossingModel`,
  `crossingFree_strictlyLessFree`, `crossingFree_models_iff_entailsPos`.
- Section 3 (Algorithm 3 & Freest Model): `IsSparseCrossingCover`, `sparseCrossingModel`,
  `sparseCrossingModel_isFreer`, `sparseCrossingFree_strictlyLessFree`,
  `sparseCrossingSystem`, `sparseCrossing_preserves_neg`, `sparseCrossingGreedyList`,
  `CrossIterAtom`, `initialFreeModel`, `freestPosModel`, `freestPosModel_models_iff_entailsPos`,
  `freestPosModel_isFreer`, `freestPosModel_models_of_consistent`.
- Section 4 (Algorithms 4 & 5): `restrictMasterAtoms`, `subModelTrace`, `traceReduction`,
  `traceReduction_preserves_trace`, `traceReduction_preserves_traceConstraints`,
  `dualDiscriminant`, `restrictDualAtoms`, `dualReduction`, `dualReduction_card_le`,
  `dualReduction_preserves_neg`.
- Section 5 (Theorem 5): `AtomizedModel.removeAtom`, `AtomizedModel.IsLiterallyRedundant`,
  `AtomizedModel.IsProperlyRedundant`, `literallyRedundant_elim_counterexample`,
  `redundantAtom_iff`, `redundantAtom_nonempty_iff`.

## Formalization notes

- Theorem 5 (Appendix B, `main.tex:6855-6863`): literal wording omits `η ≠ φ`, making every atom
  trivially redundant (`literallyRedundant_elim_counterexample`). The source proof
  (`main.tex:6863`) invokes `"some other atom η_c < c"`, giving `IsProperlyRedundant` and
  `redundantAtom_iff` (and `redundantAtom_nonempty_iff` with a non-universality guard on nonempty
  terms; see `README.md`).
-/

public section

namespace Papers.arxiv_1803_05252

universe u v w

section GraphDefs

variable {C : Type u} {A : Type v} {B : Type w}

/-! ### 1. Full Crossing on `AlgebraGraphSystem` and Theorem 1 -/

/-- Atom universe for the one-step Full Crossing graph expansion (`main.tex:2853-2866`,
`6751-6798`). -/
inductive FullCrossGraphAtom (A : Type v) : Type v where
  /-- An original atom prior to deletion. -/
  | old : A → FullCrossGraphAtom A
  /-- A primed copy `ε'` edged only to `ε ∈ GL^a(b)`. -/
  | primed : A → FullCrossGraphAtom A
  /-- A crossed atom `ψ_{φ, ε}` edged to `φ ∈ GL^a(a) \ GL^a(b)` and `ε ∈ GL^a(b)`. -/
  | crossed : A → A → FullCrossGraphAtom A

private def liftCrossMaster : MasterVertex C A → MasterVertex C (FullCrossGraphAtom A)
  | .term t => .term t
  | .atom φ => .atom (.old φ)

private def liftCrossDual : DualVertex C A B → DualVertex C (FullCrossGraphAtom A) B
  | .dual x => .dual (liftCrossMaster x)
  | .atom ζ => .atom ζ

private def fullCrossMasterAdj (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (x y : MasterVertex C (FullCrossGraphAtom A)) : Prop :=
  (∃ x₀ y₀, x = liftCrossMaster x₀ ∧ y = liftCrossMaster y₀ ∧ S.masterGraph.Adj x₀ y₀) ∨
  (∃ ε, ε ∈ S.GLa (.term b) ∧ x = .atom (.primed ε) ∧ y = .atom (.old ε)) ∨
  (∃ φ ε, φ ∈ S.GLa (.term a) ∧ φ ∉ S.GLa (.term b) ∧ ε ∈ S.GLa (.term b) ∧
    x = .atom (.crossed φ ε) ∧ (y = .atom (.old φ) ∨ y = .atom (.old ε)))

private def fullCrossDualAdj (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (u v : DualVertex C (FullCrossGraphAtom A) B) : Prop :=
  (∃ u₀ v₀, u = liftCrossDual u₀ ∧ v = liftCrossDual v₀ ∧ S.dualGraph.Adj u₀ v₀) ∨
  (∃ ε, ε ∈ S.GLa (.term b) ∧
    u = .dual (.atom (.old ε)) ∧ v = .dual (.atom (.primed ε))) ∨
  (∃ φ ε, φ ∈ S.GLa (.term a) ∧ φ ∉ S.GLa (.term b) ∧ ε ∈ S.GLa (.term b) ∧
    (u = .dual (.atom (.old φ)) ∨ u = .dual (.atom (.old ε))) ∧
    v = .dual (.atom (.crossed φ ε)))

/-- One-step Full Crossing graph expansion (`main.tex:2853-2866`, `6774-6784`) of `a` into `b`
on an `AlgebraGraphSystem`. -/
def fullCrossGraphStep (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) :
    AlgebraGraphSystem C (FullCrossGraphAtom A) B where
  masterGraph := { Adj := fullCrossMasterAdj S a b }
  dualGraph := { Adj := fullCrossDualAdj S a b }

private lemma mReach_liftCrossMaster {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C}
    {x₀ y₀ : MasterVertex C A} (h : S.mReach x₀ y₀) :
    (fullCrossGraphStep S a b).mReach (liftCrossMaster x₀) (liftCrossMaster y₀) := by
  rw [AlgebraGraphSystem.mReach_def] at h ⊢; dsimp only [fullCrossGraphStep]
  induction h with
  | refl => exact .refl | tail _ hs ih => exact .tail ih (Or.inl ⟨_, _, rfl, rfl, hs⟩)

private lemma dReach_liftCrossDual {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C}
    {u₀ v₀ : DualVertex C A B} (h : S.dReach u₀ v₀) :
    (fullCrossGraphStep S a b).dReach (liftCrossDual u₀) (liftCrossDual v₀) := by
  rw [AlgebraGraphSystem.dReach_def] at h ⊢; dsimp only [fullCrossGraphStep]
  induction h with
  | refl => exact .refl | tail _ hs ih => exact .tail ih (Or.inl ⟨_, _, rfl, rfl, hs⟩)

private lemma mReach_liftCrossMaster_iff (S : AlgebraGraphSystem C A B)
    (a b : FreeSemilatSup C) (x₀ y₀ : MasterVertex C A) :
    (fullCrossGraphStep S a b).mReach (liftCrossMaster x₀) (liftCrossMaster y₀) ↔
      S.mReach x₀ y₀ := by
  refine ⟨fun h ↦ ?_, mReach_liftCrossMaster⟩
  have hinv : ∀ z, (fullCrossGraphStep S a b).mReach (liftCrossMaster x₀) z →
      match z with
      | .term t => S.mReach x₀ (.term t)
      | .atom (.old y) => S.mReach x₀ (.atom y)
      | _ => False := by
    intro z hz; rw [AlgebraGraphSystem.mReach_def] at hz; dsimp only [fullCrossGraphStep] at hz
    induction hz with
    | refl => cases x₀ <;> (dsimp [liftCrossMaster]; rw [AlgebraGraphSystem.mReach_def])
    | tail _ hs ih =>
      rcases hs with ⟨x₁, y₁, rfl, rfl, hadj⟩ | ⟨_, _, rfl, _⟩ | ⟨_, _, _, _, _, rfl, _⟩
      · have hx₁ : S.mReach x₀ x₁ := by cases x₁ <;> exact ih
        rw [AlgebraGraphSystem.mReach_def] at hx₁
        have hy₁ : S.mReach x₀ y₁ := by rw [AlgebraGraphSystem.mReach_def]; exact .tail hx₁ hadj
        cases y₁ <;> exact hy₁
      all_goals cases ih
  cases y₀ <;> exact hinv _ h

private lemma head_mReach_lift {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C}
    {ψ : FullCrossGraphAtom A} {x₀ : MasterVertex C A} {t : FreeSemilatSup C}
    (hadj : fullCrossMasterAdj S a b (.atom ψ) (liftCrossMaster x₀))
    (hr : S.mReach x₀ (.term t)) : (fullCrossGraphStep S a b).mReach (.atom ψ) (.term t) := by
  have h1 := mReach_liftCrossMaster (a := a) (b := b) hr
  rw [AlgebraGraphSystem.mReach_def] at h1 ⊢; exact .head hadj h1

private lemma mReach_primed_term_iff (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (ε : A) (t : FreeSemilatSup C) :
    (fullCrossGraphStep S a b).mReach (.atom (.primed ε)) (.term t) ↔
      ε ∈ S.GLa (.term b) ∧ S.mReach (.atom ε) (.term t) := by
  refine ⟨fun h ↦ ?_, fun ⟨hε, hr⟩ ↦ head_mReach_lift (Or.inr (Or.inl ⟨ε, hε, rfl, rfl⟩)) hr⟩
  rw [AlgebraGraphSystem.mReach_def] at h
  rcases Relation.ReflTransGen.cases_head h with heq | ⟨w, hadj, hw⟩
  · simp at heq
  · dsimp only [fullCrossGraphStep] at hadj
    rcases hadj with ⟨x₀, _, hx, _, _⟩ | ⟨_, hε', hx, rfl⟩ | ⟨_, _, _, _, _, hx, _⟩
    · cases x₀ <;> simp [liftCrossMaster] at hx
    · simp only [MasterVertex.atom.injEq, FullCrossGraphAtom.primed.injEq] at hx; subst hx
      rw [← AlgebraGraphSystem.mReach_def] at hw
      exact ⟨hε', (mReach_liftCrossMaster_iff S a b (.atom ε) (.term t)).mp hw⟩
    · simp at hx

private lemma mReach_crossed_term_iff (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (φ ε : A) (t : FreeSemilatSup C) :
    (fullCrossGraphStep S a b).mReach (.atom (.crossed φ ε)) (.term t) ↔
      φ ∈ S.GLa (.term a) ∧ φ ∉ S.GLa (.term b) ∧ ε ∈ S.GLa (.term b) ∧
        (S.mReach (.atom φ) (.term t) ∨ S.mReach (.atom ε) (.term t)) := by
  constructor
  · intro h; rw [AlgebraGraphSystem.mReach_def] at h
    rcases Relation.ReflTransGen.cases_head h with heq | ⟨w, hadj, hw⟩
    · simp at heq
    · dsimp only [fullCrossGraphStep] at hadj
      rcases hadj with ⟨x₀, _, hx, _, _⟩ | ⟨_, _, hx, _⟩ | ⟨_, _, hφ', hn, hε', hx, hw_eq⟩
      · cases x₀ <;> simp [liftCrossMaster] at hx
      · simp at hx
      · simp only [MasterVertex.atom.injEq, FullCrossGraphAtom.crossed.injEq] at hx
        rcases hx with ⟨rfl, rfl⟩; rw [← AlgebraGraphSystem.mReach_def] at hw
        refine ⟨hφ', hn, hε', hw_eq.elim (fun h ↦ ?_) (fun h ↦ ?_)⟩
        · subst h; exact Or.inl ((mReach_liftCrossMaster_iff S a b (.atom φ) (.term t)).mp hw)
        · subst h; exact Or.inr ((mReach_liftCrossMaster_iff S a b (.atom ε) (.term t)).mp hw)
  · rintro ⟨hφ, hn, hε, hr | hr⟩
    · exact head_mReach_lift (Or.inr (Or.inr ⟨φ, ε, hφ, hn, hε, rfl, Or.inl rfl⟩)) hr
    · exact head_mReach_lift (Or.inr (Or.inr ⟨φ, ε, hφ, hn, hε, rfl, Or.inr rfl⟩)) hr

private lemma mReach_no_pred_new (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (ψ χ : FullCrossGraphAtom A) (hnew : ∀ φ, χ ≠ .old φ)
    (h : (fullCrossGraphStep S a b).mReach (.atom ψ) (.atom χ)) : ψ = χ := by
  rw [AlgebraGraphSystem.mReach_def] at h
  rcases Relation.ReflTransGen.cases_tail h with heq | ⟨w, _, hadj⟩
  · simp only [MasterVertex.atom.injEq] at heq; exact heq.symm
  · dsimp only [fullCrossGraphStep] at hadj
    rcases hadj with ⟨_, y₀, _, hy, _⟩ | ⟨_, _, _, hy⟩ | ⟨_, _, _, _, _, _, hy | hy⟩
    · cases y₀ <;> simp only [liftCrossMaster, MasterVertex.atom.injEq, reduceCtorEq] at hy
      exact absurd hy (hnew _)
    all_goals (simp only [MasterVertex.atom.injEq] at hy; exact absurd hy (hnew _))

/-- Full Crossing graph expansion preserves `AlgebraGraphSystem.IsValid`. -/
theorem fullCrossGraphStep_isValid {S : AlgebraGraphSystem C A B} (hS : S.IsValid)
    (a b : FreeSemilatSup C) : (fullCrossGraphStep S a b).IsValid where
  const_to_term c t hct := by
    have h := hS.const_to_term c t hct; rw [MasterVertex.const_def] at h ⊢
    exact mReach_liftCrossMaster h
  atom_to_term_iff ψ t := by
    simp only [MasterVertex.const_def]
    cases ψ with
    | old φ =>
      have h1 (r) : (fullCrossGraphStep S a b).mReach (.atom (.old φ)) (.term r) ↔
          S.mReach (.atom φ) (.term r) := mReach_liftCrossMaster_iff S a b (.atom φ) (.term r)
      simp only [h1]; simpa only [MasterVertex.const_def] using hS.atom_to_term_iff φ t
    | primed ε =>
      simp only [mReach_primed_term_iff, hS.atom_to_term_iff ε t, MasterVertex.const_def]
      exact ⟨fun ⟨hε, c, hc, h⟩ ↦ ⟨c, hc, hε, h⟩, fun ⟨c, hc, hε, h⟩ ↦ ⟨hε, c, hc, h⟩⟩
    | crossed φ ε =>
      simp only [mReach_crossed_term_iff, hS.atom_to_term_iff φ t, hS.atom_to_term_iff ε t,
        MasterVertex.const_def]
      exact ⟨fun ⟨hφ, hn, hε, h⟩ ↦ h.elim (fun ⟨c, hc, hr⟩ ↦ ⟨c, hc, hφ, hn, hε, Or.inl hr⟩)
          (fun ⟨c, hc, hr⟩ ↦ ⟨c, hc, hφ, hn, hε, Or.inr hr⟩),
        fun ⟨c, hc, hφ, hn, hε, h⟩ ↦ ⟨hφ, hn, hε, h.elim (fun hr ↦ Or.inl ⟨c, hc, hr⟩)
          (fun hr ↦ Or.inr ⟨c, hc, hr⟩)⟩⟩
  reverse_edge x y hxy := by
    dsimp only [fullCrossGraphStep] at hxy
    rcases hxy with ⟨x₀, y₀, rfl, rfl, hadj⟩ | ⟨ε, hε, rfl, rfl⟩ | ⟨φ, ε, hφ, hn, hε, rfl, hy⟩
    · exact dReach_liftCrossDual (hS.reverse_edge x₀ y₀ hadj)
    · rw [AlgebraGraphSystem.dReach_def]; exact .single (Or.inr (Or.inl ⟨ε, hε, rfl, rfl⟩))
    · rw [AlgebraGraphSystem.dReach_def]
      rcases hy with rfl | rfl <;>
        exact .single (Or.inr (Or.inr ⟨φ, ε, hφ, hn, hε, by simp, rfl⟩))

private def invCrossDual (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) (ζ : B) :
    DualVertex C (FullCrossGraphAtom A) B → Prop
  | .atom ζ' => S.dReach (.atom ζ) (.atom ζ')
  | .dual (.term t) => S.dReach (.atom ζ) (.dual (.term t))
  | .dual (.atom (.old φ)) => S.dReach (.atom ζ) (.dual (.atom φ))
  | .dual (.atom (.primed ε)) => ε ∈ S.GLa (.term b) ∧ S.dReach (.atom ζ) (.dual (.atom ε))
  | .dual (.atom (.crossed φ ε)) =>
      φ ∈ S.GLa (.term a) ∧ φ ∉ S.GLa (.term b) ∧ ε ∈ S.GLa (.term b) ∧
        (S.dReach (.atom ζ) (.dual (.atom φ)) ∨ S.dReach (.atom ζ) (.dual (.atom ε)))

private lemma dReach_invCrossDual {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C} {ζ : B}
    {v : DualVertex C (FullCrossGraphAtom A) B}
    (h : (fullCrossGraphStep S a b).dReach (.atom ζ) v) : invCrossDual S a b ζ v := by
  rw [AlgebraGraphSystem.dReach_def] at h; dsimp only [fullCrossGraphStep] at h
  induction h with
  | refl => dsimp [invCrossDual]; rw [AlgebraGraphSystem.dReach_def]
  | tail _ hs ih =>
    rcases hs with ⟨u₀, v₀, rfl, rfl, hadj⟩ | ⟨_, hε, rfl, rfl⟩ | ⟨φ, ε, hφ, hn, hε, hu, rfl⟩
    · have hu₀ : S.dReach (.atom ζ) u₀ := by
        cases u₀ with | atom _ => exact ih | dual x₀ => cases x₀ <;> exact ih
      rw [AlgebraGraphSystem.dReach_def] at hu₀
      have hv₀ : S.dReach (.atom ζ) v₀ := by
        rw [AlgebraGraphSystem.dReach_def]; exact .tail hu₀ hadj
      cases v₀ with | atom _ => exact hv₀ | dual y₀ => cases y₀ <;> exact hv₀
    · exact ⟨hε, ih⟩
    · exact ⟨hφ, hn, hε, hu.elim (fun h ↦ by subst h; exact Or.inl ih)
        (fun h ↦ by subst h; exact Or.inr ih)⟩

private lemma tail_dReach_cross {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C} {ζ : B}
    {u₀ : DualVertex C A B} {ψ : FullCrossGraphAtom A} (hr : S.dReach (.atom ζ) u₀)
    (hadj : fullCrossDualAdj S a b (liftCrossDual u₀) (.dual (.atom ψ))) :
    (fullCrossGraphStep S a b).dReach (.atom ζ) (.dual (.atom ψ)) := by
  have h1 := dReach_liftCrossDual (a := a) (b := b) hr
  rw [AlgebraGraphSystem.dReach_def] at h1 ⊢; exact .tail h1 hadj

/-- In `fullCrossGraphStep`, every primed copy `ε'` (`ε ∈ GL^a(b)`) preserves `dualGLa [ε]`. -/
theorem fullCrossGraphStep_dualGLa_primed (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    {ε : A} (hε : ε ∈ S.GLa (.term b)) :
    (fullCrossGraphStep S a b).dualGLa (.dual (.atom (.primed ε))) =
      S.dualGLa (.dual (.atom ε)) := by
  ext ζ; simp only [AlgebraGraphSystem.mem_dualGLa]
  exact ⟨fun h ↦ (dReach_invCrossDual h).2,
    fun h ↦ tail_dReach_cross h (Or.inr (Or.inl ⟨ε, hε, rfl, rfl⟩))⟩

/-- In `fullCrossGraphStep`, each crossed atom `ψ_{φ, ε}` has
`dualGLa [ψ_{φ, ε}] = dualGLa [φ] ∪ dualGLa [ε]`. -/
theorem fullCrossGraphStep_dualGLa_crossed (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    {φ ε : A} (hφ : φ ∈ S.GLa (.term a) \ S.GLa (.term b)) (hε : ε ∈ S.GLa (.term b)) :
    (fullCrossGraphStep S a b).dualGLa (.dual (.atom (.crossed φ ε))) =
      S.dualGLa (.dual (.atom φ)) ∪ S.dualGLa (.dual (.atom ε)) := by
  ext ζ; simp only [AlgebraGraphSystem.mem_dualGLa, Set.mem_union]
  exact ⟨fun h ↦ (dReach_invCrossDual h).2.2.2, fun h ↦ h.elim
    (fun hr ↦ tail_dReach_cross hr (Or.inr (Or.inr ⟨φ, ε, hφ.1, hφ.2, hε, Or.inl rfl, rfl⟩)))
    (fun hr ↦ tail_dReach_cross hr (Or.inr (Or.inr ⟨φ, ε, hφ.1, hφ.2, hε, Or.inr rfl, rfl⟩)))⟩

/-- The trace of a primed atom `ε'` in `fullCrossGraphStep` equals `S.dualGLa (.dual (.atom ε))`.
-/
theorem fullCrossGraphStep_trace_primed (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    {ε : A} (hε : ε ∈ S.GLa (.term b)) :
    (fullCrossGraphStep S a b).trace (.atom (.primed ε)) = S.dualGLa (.dual (.atom ε)) := by
  rw [AlgebraGraphSystem.trace_atom_of_no_pred _ (fun ψ h ↦
    mReach_no_pred_new S a b ψ (.primed ε) (fun _ hc ↦ by cases hc) h)]
  exact fullCrossGraphStep_dualGLa_primed S a b hε

/-- The trace of a crossed atom `ψ_{φ, ε}` in `fullCrossGraphStep` equals
`dualGLa [φ] ∪ dualGLa [ε]`. -/
theorem fullCrossGraphStep_trace_crossed (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    {φ ε : A} (hφ : φ ∈ S.GLa (.term a) \ S.GLa (.term b)) (hε : ε ∈ S.GLa (.term b)) :
    (fullCrossGraphStep S a b).trace (.atom (.crossed φ ε)) =
      S.dualGLa (.dual (.atom φ)) ∪ S.dualGLa (.dual (.atom ε)) := by
  rw [AlgebraGraphSystem.trace_atom_of_no_pred _ (fun ψ h ↦
    mReach_no_pred_new S a b ψ (.crossed φ ε) (fun _ hc ↦ by cases hc) h)]
  exact fullCrossGraphStep_dualGLa_crossed S a b hφ hε

/-- Replacement atoms in `fullCrossGraphStep S a b` for an atom `φ` involved in crossing `a` into
`b` (`main.tex:6752-6795`). -/
def fullCrossReplacements (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) (φ : A) :
    Set (FullCrossGraphAtom A) :=
  { ψ |
    (φ ∈ S.GLa (.term b) ∧
      (ψ = .primed φ ∨ ∃ α ∈ S.GLa (.term a) \ S.GLa (.term b), ψ = .crossed α φ)) ∨
    (φ ∉ S.GLa (.term b) ∧ ∃ ε ∈ S.GLa (.term b), ψ = .crossed φ ε) }

lemma fullCrossReplacements_def (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) (φ : A) :
    fullCrossReplacements S a b φ =
      { ψ |
        (φ ∈ S.GLa (.term b) ∧
          (ψ = .primed φ ∨ ∃ α ∈ S.GLa (.term a) \ S.GLa (.term b), ψ = .crossed α φ)) ∨
        (φ ∉ S.GLa (.term b) ∧ ∃ ε ∈ S.GLa (.term b), ψ = .crossed φ ε) } := by rfl

/-- Post-crossing trace ${\bf Tr}(\odot_j \varphi_j)$ of the replacement atoms for `φ`. -/
def fullCrossReplacementTrace (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (φ : A) : Set B :=
  ⋂ ψ ∈ fullCrossReplacements S a b φ, (fullCrossGraphStep S a b).trace (.atom ψ)

lemma fullCrossReplacementTrace_def (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (φ : A) : fullCrossReplacementTrace S a b φ =
      ⋂ ψ ∈ fullCrossReplacements S a b φ, (fullCrossGraphStep S a b).trace (.atom ψ) := by rfl

/-- Crossing `φ ∈ GL^a(a) \ GL^a(b)` into `b` yields trace `dualGLa [φ] ∪ trace b`
(`main.tex:6788-6795`). -/
theorem fullCrossReplacementTrace_of_mem_sdiff (S : AlgebraGraphSystem C A B)
    (a b : FreeSemilatSup C) {φ : A} (hφ : φ ∈ S.GLa (.term a) \ S.GLa (.term b)) :
    fullCrossReplacementTrace S a b φ = S.dualGLa (.dual (.atom φ)) ∪ S.trace (.term b) := by
  ext ζ; rw [fullCrossReplacementTrace_def, fullCrossReplacements_def]
  simp only [Set.mem_iInter, Set.mem_union]; constructor
  · intro h; by_cases hζ : ζ ∈ S.dualGLa (.dual (.atom φ))
    · exact Or.inl hζ
    · refine Or.inr (AlgebraGraphSystem.mem_trace.mpr fun ε hε ↦ ?_)
      have hc := h (.crossed φ ε) (Or.inr ⟨hφ.2, ε, hε, rfl⟩)
      rw [fullCrossGraphStep_trace_crossed S a b hφ hε] at hc; exact hc.resolve_left hζ
  · rintro (hζ | hζ) ψ (⟨hb, _⟩ | ⟨_, ε, hε, rfl⟩)
    exacts [False.elim (hφ.2 hb),
      by rw [fullCrossGraphStep_trace_crossed S a b hφ hε]; exact Or.inl hζ,
      False.elim (hφ.2 hb),
      by rw [fullCrossGraphStep_trace_crossed S a b hφ hε]
         exact Or.inr ((AlgebraGraphSystem.mem_trace.mp hζ) ε hε)]

/-- An atom `φ ∈ GL^a(b)` always preserves `dualGLa [φ]` under Full Crossing (`main.tex:6764`).
-/
theorem fullCrossReplacementTrace_of_mem_b (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    {φ : A} (hφ : φ ∈ S.GLa (.term b)) :
    fullCrossReplacementTrace S a b φ = S.dualGLa (.dual (.atom φ)) := by
  ext ζ; rw [fullCrossReplacementTrace_def, fullCrossReplacements_def]
  simp only [Set.mem_iInter]; constructor
  · intro h; have hp := h (.primed φ) (Or.inl ⟨hφ, Or.inl rfl⟩)
    rwa [fullCrossGraphStep_trace_primed S a b hφ] at hp
  · rintro hζ ψ (⟨_, rfl | ⟨α, hα, rfl⟩⟩ | ⟨hn, _⟩)
    · rwa [fullCrossGraphStep_trace_primed S a b hφ]
    · rw [fullCrossGraphStep_trace_crossed S a b hα hφ]; exact Or.inr hζ
    · exact False.elim (hn hφ)

/-- **Theorem 1** (Appendix B, `main.tex:6751-6798`, `label: crossingTheorem`): under Full Crossing
of `a` into `b` in `S`, all involved minimal atoms
`Φ = (GL^a(a) \ GL^a(b)) ∪ (GL^a(b) \ GL^a(a))` remain trace-invariant if and only if
`S.trace (.term b) ⊆ S.trace (.term a)`. -/
theorem crossingTheorem (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (hmin : ∀ φ ∈ (S.GLa (.term a) \ S.GLa (.term b)) ∪ (S.GLa (.term b) \ S.GLa (.term a)),
      ∀ ψ : A, S.mReach (.atom ψ) (.atom φ) → ψ = φ) :
    (∀ φ ∈ (S.GLa (.term a) \ S.GLa (.term b)) ∪ (S.GLa (.term b) \ S.GLa (.term a)),
      fullCrossReplacementTrace S a b φ = S.trace (.atom φ)) ↔
      S.trace (.term b) ⊆ S.trace (.term a) := by
  constructor
  · intro hinv ζ hζb; rw [AlgebraGraphSystem.mem_trace]; intro φ hφa
    by_cases hφb : φ ∈ S.GLa (.term b)
    · exact AlgebraGraphSystem.mem_trace.mp hζb φ hφb
    · have heq := hinv φ (Or.inl ⟨hφa, hφb⟩)
      rw [fullCrossReplacementTrace_of_mem_sdiff S a b ⟨hφa, hφb⟩,
        AlgebraGraphSystem.trace_atom_of_no_pred φ (hmin φ (Or.inl ⟨hφa, hφb⟩))] at heq
      rw [← heq]; exact Or.inr hζb
  · intro hsub φ hφΦ; rw [AlgebraGraphSystem.trace_atom_of_no_pred φ (hmin φ hφΦ)]
    rcases hφΦ with hφa | hφb
    · rw [fullCrossReplacementTrace_of_mem_sdiff S a b hφa]; ext ζ
      simp only [Set.mem_union, or_iff_left_iff_imp]
      exact fun hζb ↦ (AlgebraGraphSystem.mem_trace.mp (hsub hζb)) φ hφa.1
    · exact fullCrossReplacementTrace_of_mem_b S a b hφb.1

end GraphDefs

section ModelFullCross

variable {C : Type u} {A : Type v}

/-! ### 2. Full Crossing on `AtomizedModel` and Theorem 6 -/

/-- Atom type after a Full or Sparse Crossing step (`main.tex:2853-2866`). -/
inductive FullCrossAtom (A : Type v) : Type v where
  /-- An uncrossed atom (or primed copy of an atom in `b`). -/
  | untouched : A → FullCrossAtom A
  /-- A crossed atom replacing `(φ, ε)`. -/
  | crossed : A → A → FullCrossAtom A

/-- Full Crossing of term `a` into term `b` on an atomized model `M` (`main.tex:2853-2866`). -/
def fullCrossingModel (M : AtomizedModel C A) (a b : FreeSemilatSup C) :
    AtomizedModel C (FullCrossAtom A) where
  constAtoms c :=
    { ψ : FullCrossAtom A |
      match ψ with
      | .untouched γ => γ ∉ M.discriminant a b ∧ γ ∈ M.constAtoms c
      | .crossed φ ε =>
          φ ∈ M.discriminant a b ∧ ε ∈ M.termAtoms b ∧
            (φ ∈ M.constAtoms c ∨ ε ∈ M.constAtoms c) }

lemma fullCrossingModel_constAtoms_def (M : AtomizedModel C A) (a b : FreeSemilatSup C) (c : C) :
    (fullCrossingModel M a b).constAtoms c =
      { ψ : FullCrossAtom A |
        match ψ with
        | .untouched γ => γ ∉ M.discriminant a b ∧ γ ∈ M.constAtoms c
        | .crossed φ ε => φ ∈ M.discriminant a b ∧ ε ∈ M.termAtoms b ∧
            (φ ∈ M.constAtoms c ∨ ε ∈ M.constAtoms c) } := by
  unfold fullCrossingModel; rfl

@[simp, grind =]
lemma mem_fullCrossingModel_constAtoms_untouched {M : AtomizedModel C A}
    {a b : FreeSemilatSup C} {c : C} {γ : A} :
    .untouched γ ∈ (fullCrossingModel M a b).constAtoms c ↔
      γ ∉ M.discriminant a b ∧ γ ∈ M.constAtoms c := by rw [fullCrossingModel_constAtoms_def]; rfl

@[simp, grind =]
lemma mem_fullCrossingModel_constAtoms_crossed {M : AtomizedModel C A}
    {a b : FreeSemilatSup C} {c : C} {φ ε : A} :
    .crossed φ ε ∈ (fullCrossingModel M a b).constAtoms c ↔
      φ ∈ M.discriminant a b ∧ ε ∈ M.termAtoms b ∧
        (φ ∈ M.constAtoms c ∨ ε ∈ M.constAtoms c) := by rw [fullCrossingModel_constAtoms_def]; rfl

@[grind =]
lemma mem_fullCrossingModel_termAtoms_untouched {M : AtomizedModel C A}
    {a b t : FreeSemilatSup C} {γ : A} :
    .untouched γ ∈ (fullCrossingModel M a b).termAtoms t ↔
      γ ∉ M.discriminant a b ∧ γ ∈ M.termAtoms t := by
  simp only [AtomizedModel.mem_termAtoms, mem_fullCrossingModel_constAtoms_untouched]
  exact ⟨fun ⟨c, hc, hn, hγ⟩ ↦ ⟨hn, c, hc, hγ⟩, fun ⟨hn, c, hc, hγ⟩ ↦ ⟨c, hc, hn, hγ⟩⟩

@[grind =]
lemma mem_fullCrossingModel_termAtoms_crossed {M : AtomizedModel C A}
    {a b t : FreeSemilatSup C} {φ ε : A} :
    .crossed φ ε ∈ (fullCrossingModel M a b).termAtoms t ↔
      φ ∈ M.discriminant a b ∧ ε ∈ M.termAtoms b ∧
        (φ ∈ M.termAtoms t ∨ ε ∈ M.termAtoms t) := by
  simp only [AtomizedModel.mem_termAtoms, mem_fullCrossingModel_constAtoms_crossed]
  exact ⟨fun ⟨c, hc, hφ, hε, h⟩ ↦ ⟨hφ, hε, h.imp (fun h ↦ ⟨c, hc, h⟩) (fun h ↦ ⟨c, hc, h⟩)⟩,
    fun ⟨hφ, hε, h⟩ ↦ h.elim (fun ⟨c, hc, h⟩ ↦ ⟨c, hc, hφ, hε, Or.inl h⟩)
      (fun ⟨c, hc, h⟩ ↦ ⟨c, hc, hφ, hε, Or.inr h⟩)⟩

/-- Full Crossing preserves all positive order relations (`main.tex:2895`, `6877`). -/
theorem fullCrossingModel_preserves_pos (M : AtomizedModel C A) {d e p q : FreeSemilatSup C}
    (hpq : M.modelLe p q) : (fullCrossingModel M d e).modelLe p q := by
  rw [AtomizedModel.modelLe_iff] at hpq ⊢; rintro (γ | ⟨φ, ε⟩) hψ
  · rw [mem_fullCrossingModel_termAtoms_untouched] at hψ ⊢; exact ⟨hψ.1, hpq hψ.2⟩
  · rw [mem_fullCrossingModel_termAtoms_crossed] at hψ ⊢
    exact ⟨hψ.1, hψ.2.1, hψ.2.2.imp (fun h ↦ hpq h) (fun h ↦ hpq h)⟩

/-- Full Crossing of `d` into `e` enforces `d ≤ e` (`main.tex:2866`, `6877`). -/
theorem fullCrossingModel_le (M : AtomizedModel C A) (d e : FreeSemilatSup C) :
    (fullCrossingModel M d e).modelLe d e := by
  rw [AtomizedModel.modelLe_iff]; rintro (γ | ⟨φ, ε⟩) hψ
  · rw [mem_fullCrossingModel_termAtoms_untouched] at hψ ⊢
    exact ⟨hψ.1, by_contra fun hn ↦ hψ.1 ((AtomizedModel.mem_discriminant M).mpr ⟨hψ.2, hn⟩)⟩
  · rw [mem_fullCrossingModel_termAtoms_crossed] at hψ ⊢; exact ⟨hψ.1, hψ.2.1, Or.inr hψ.2.1⟩

/-- `M` is always as free or freer than `fullCrossingModel M d e`. -/
theorem fullCrossingModel_isFreer (M : AtomizedModel C A) (d e : FreeSemilatSup C) :
    IsFreer M.constAtoms (fullCrossingModel M d e).constAtoms := by
  rw [isFreer_iff_pos]; intro a b hab; rw [← AtomizedModel.modelLe_iff_satisfiesPos] at hab ⊢
  exact fullCrossingModel_preserves_pos M hab

/-- **Theorem 6(i)** (Appendix B, `main.tex:6867-6870`, `label: crossingFree`): if
`¬ M.modelLe d e`, then `fullCrossingModel M d e` is strictly less free than `M`. -/
theorem crossingFree_strictlyLessFree (M : AtomizedModel C A) {d e : FreeSemilatSup C}
    (hne : ¬ M.modelLe d e) :
    IsStrictlyFreer M.constAtoms (fullCrossingModel M d e).constAtoms := by
  rw [IsStrictlyFreer_def]; refine ⟨fullCrossingModel_isFreer M d e, d, e, ?_, ?_⟩
  · rwa [satisfiesNeg_iff, ← SatisfiesPos_def, ← AtomizedModel.modelLe_iff_satisfiesPos]
  · rw [← AtomizedModel.modelLe_iff_satisfiesPos]; exact fullCrossingModel_le M d e

/-- Semilattice characterization of `fullCrossingModel` (`main.tex:6879-6884`). -/
theorem fullCrossingModel_le_iff (M : AtomizedModel C A) (d e a b : FreeSemilatSup C) :
    (fullCrossingModel M d e).modelLe a b ↔
      M.modelLe a b ∨ (M.modelLe e b ∧ M.modelLe (a ⊔ d) (b ⊔ d)) := by
  constructor
  · intro hle; by_cases hab : M.modelLe a b
    · exact Or.inl hab
    · right; rw [AtomizedModel.not_modelLe_iff_discriminant_nonempty] at hab
      rcases hab with ⟨φ₀, hφ₀⟩; rw [AtomizedModel.mem_discriminant] at hφ₀
      have hφ₀_disc : φ₀ ∈ M.discriminant d e := by_contra fun hnot ↦
        hφ₀.2 (mem_fullCrossingModel_termAtoms_untouched.mp ((AtomizedModel.modelLe_iff _).mp
          hle (mem_fullCrossingModel_termAtoms_untouched.mpr ⟨hnot, hφ₀.1⟩))).2
      refine ⟨(AtomizedModel.modelLe_iff _).mpr fun ε hε ↦ ?_, ?_⟩
      · have hc := mem_fullCrossingModel_termAtoms_crossed.mpr ⟨hφ₀_disc, hε, Or.inl hφ₀.1⟩
        exact (mem_fullCrossingModel_termAtoms_crossed.mp
          ((AtomizedModel.modelLe_iff _).mp hle hc)).2.2.resolve_left hφ₀.2
      · rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_sup, AtomizedModel.termAtoms_sup]
        rintro φ (hφa | hφd)
        · by_cases hφb : φ ∈ M.termAtoms b
          · exact Or.inl hφb
          · right; by_contra hφd
            have hu : FullCrossAtom.untouched φ ∈ (fullCrossingModel M d e).termAtoms a :=
              mem_fullCrossingModel_termAtoms_untouched.mpr
                ⟨fun hd ↦ hφd ((AtomizedModel.mem_discriminant M).mp hd).1, hφa⟩
            exact hφb (mem_fullCrossingModel_termAtoms_untouched.mp
              ((AtomizedModel.modelLe_iff _).mp hle hu)).2
        · exact Or.inr hφd
  · rintro (hab | ⟨heb, had⟩)
    · exact fullCrossingModel_preserves_pos M hab
    · have heb' := fullCrossingModel_preserves_pos M (d := d) (e := e) heb
      have had' := fullCrossingModel_preserves_pos M (d := d) (e := e) had
      have hde' := fullCrossingModel_le M d e
      rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_sup,
        AtomizedModel.termAtoms_sup] at had'
      rw [AtomizedModel.modelLe_iff] at heb' hde' ⊢
      exact fun ψ hψa ↦ (had' (Or.inl hψa)).elim id (fun h ↦ heb' (hde' h))

/-- **Theorem 6(ii)** (Appendix B, `main.tex:6867-6874`, `label: crossingFree`):
`(fullCrossingModel M d e)` models `a ≤ b` if and only if `T⁺(M) ∪ {(d, e)}` semantically entails
`a ≤ b`. -/
theorem crossingFree_models_iff_entailsPos (M : AtomizedModel C A)
    (d e a b : FreeSemilatSup C) :
    (fullCrossingModel M d e).modelLe a b ↔
      EntailsPos ⟨{r | M.modelLe r.1 r.2} ∪ {(d, e)}, ∅⟩ (a, b) := by
  constructor
  · intro hle; rw [fullCrossingModel_le_iff] at hle; rw [EntailsPos_def]
    intro S _ _ eval hsat; rw [satisfiesRelSet_iff] at hsat; rw [satisfiesPos_iff]
    rcases hle with hab | ⟨heb, had⟩
    · simpa only [satisfiesPos_iff] using hsat.1 (a, b) (Or.inl hab)
    · have h1 := hsat.1 (e, b) (Or.inl heb); have h2 := hsat.1 (a ⊔ d, b ⊔ d) (Or.inl had)
      have h3 := hsat.1 (d, e) (Or.inr rfl)
      simp only [satisfiesPos_iff, evalTerm_sup] at h1 h2 h3
      exact le_trans le_sup_left (le_trans h2 (sup_le le_rfl (le_trans h3 h1)))
  · intro hent
    have hsat : SatisfiesRelSet (fullCrossingModel M d e).constAtoms
        ⟨{r | M.modelLe r.1 r.2} ∪ {(d, e)}, ∅⟩ := by
      rw [satisfiesRelSet_iff]; refine ⟨?_, fun _ h ↦ False.elim h⟩
      rintro r (hr | rfl) <;> rw [← AtomizedModel.modelLe_iff_satisfiesPos]
      exacts [fullCrossingModel_preserves_pos M hr, fullCrossingModel_le M d e]
    simpa only [← AtomizedModel.modelLe_iff_satisfiesPos] using
      hent.elim (fullCrossingModel M d e).constAtoms hsat

end ModelFullCross

/-! ### 3. Sparse Crossing (Algorithm 3) & Freest Memorizing Model -/

section SparseAndFreest

variable {C : Type u} {A : Type v} {B : Type w}

/-- Cover condition for Sparse Crossing (`main.tex:2880-2908`, `7009-7032`). -/
def IsSparseCrossingCover (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (U : A → Set A) : Prop :=
  ∀ φ ∈ S.GLa (.term a) \ S.GLa (.term b),
    U φ ⊆ S.GLa (.term b) ∧
      (⋂ ε ∈ U φ, (S.dualGLa (.dual (.atom φ)) ∪ S.dualGLa (.dual (.atom ε)))) =
        S.dualGLa (.dual (.atom φ))

lemma isSparseCrossingCover_def (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (U : A → Set A) : IsSparseCrossingCover S a b U =
      (∀ φ ∈ S.GLa (.term a) \ S.GLa (.term b), U φ ⊆ S.GLa (.term b) ∧
        (⋂ ε ∈ U φ, (S.dualGLa (.dual (.atom φ)) ∪ S.dualGLa (.dual (.atom ε)))) =
          S.dualGLa (.dual (.atom φ))) := by rfl

/-- Sparse Crossing of `a` into `b` on an atomized model `M` using cover `U : A → Set A`
(Algorithm 3, `main.tex:7009-7032`). -/
def sparseCrossingModel (M : AtomizedModel C A) (a b : FreeSemilatSup C) (U : A → Set A) :
    AtomizedModel C (FullCrossAtom A) where
  constAtoms c :=
    { ψ : FullCrossAtom A |
      match ψ with
      | .untouched γ => γ ∉ M.discriminant a b ∧ γ ∈ M.constAtoms c
      | .crossed φ ε =>
          φ ∈ M.discriminant a b ∧ ε ∈ U φ ∧
            (φ ∈ M.constAtoms c ∨ ε ∈ M.constAtoms c) }

lemma sparseCrossingModel_constAtoms_def (M : AtomizedModel C A) (a b : FreeSemilatSup C)
    (U : A → Set A) (c : C) : (sparseCrossingModel M a b U).constAtoms c =
      { ψ : FullCrossAtom A |
        match ψ with
        | .untouched γ => γ ∉ M.discriminant a b ∧ γ ∈ M.constAtoms c
        | .crossed φ ε => φ ∈ M.discriminant a b ∧ ε ∈ U φ ∧
            (φ ∈ M.constAtoms c ∨ ε ∈ M.constAtoms c) } := by
  unfold sparseCrossingModel; rfl

@[simp, grind =]
lemma mem_sparseCrossingModel_constAtoms_untouched {M : AtomizedModel C A}
    {a b : FreeSemilatSup C} {U : A → Set A} {c : C} {γ : A} :
    .untouched γ ∈ (sparseCrossingModel M a b U).constAtoms c ↔
      γ ∉ M.discriminant a b ∧ γ ∈ M.constAtoms c := by rw [sparseCrossingModel_constAtoms_def]; rfl

@[simp, grind =]
lemma mem_sparseCrossingModel_constAtoms_crossed {M : AtomizedModel C A}
    {a b : FreeSemilatSup C} {U : A → Set A} {c : C} {φ ε : A} :
    .crossed φ ε ∈ (sparseCrossingModel M a b U).constAtoms c ↔
      φ ∈ M.discriminant a b ∧ ε ∈ U φ ∧
        (φ ∈ M.constAtoms c ∨ ε ∈ M.constAtoms c) := by rw [sparseCrossingModel_constAtoms_def]; rfl

@[grind =]
lemma mem_sparseCrossingModel_termAtoms_untouched {M : AtomizedModel C A}
    {a b t : FreeSemilatSup C} {U : A → Set A} {γ : A} :
    .untouched γ ∈ (sparseCrossingModel M a b U).termAtoms t ↔
      γ ∉ M.discriminant a b ∧ γ ∈ M.termAtoms t := by
  simp only [AtomizedModel.mem_termAtoms, mem_sparseCrossingModel_constAtoms_untouched]
  exact ⟨fun ⟨c, hc, hn, hγ⟩ ↦ ⟨hn, c, hc, hγ⟩, fun ⟨hn, c, hc, hγ⟩ ↦ ⟨c, hc, hn, hγ⟩⟩

@[grind =]
lemma mem_sparseCrossingModel_termAtoms_crossed {M : AtomizedModel C A}
    {a b t : FreeSemilatSup C} {U : A → Set A} {φ ε : A} :
    .crossed φ ε ∈ (sparseCrossingModel M a b U).termAtoms t ↔
      φ ∈ M.discriminant a b ∧ ε ∈ U φ ∧ (φ ∈ M.termAtoms t ∨ ε ∈ M.termAtoms t) := by
  simp only [AtomizedModel.mem_termAtoms, mem_sparseCrossingModel_constAtoms_crossed]
  exact ⟨fun ⟨c, hc, hφ, hε, h⟩ ↦ ⟨hφ, hε, h.imp (fun h ↦ ⟨c, hc, h⟩) (fun h ↦ ⟨c, hc, h⟩)⟩,
    fun ⟨hφ, hε, h⟩ ↦ h.elim (fun ⟨c, hc, h⟩ ↦ ⟨c, hc, hφ, hε, Or.inl h⟩)
      (fun ⟨c, hc, h⟩ ↦ ⟨c, hc, hφ, hε, Or.inr h⟩)⟩

/-- Sparse Crossing preserves all positive order relations (`main.tex:2895`). -/
theorem sparseCrossingModel_preserves_pos (M : AtomizedModel C A) {a b p q : FreeSemilatSup C}
    (U : A → Set A) (hpq : M.modelLe p q) : (sparseCrossingModel M a b U).modelLe p q := by
  rw [AtomizedModel.modelLe_iff] at hpq ⊢; rintro (γ | ⟨φ, ε⟩) hψ
  · rw [mem_sparseCrossingModel_termAtoms_untouched] at hψ ⊢; exact ⟨hψ.1, hpq hψ.2⟩
  · rw [mem_sparseCrossingModel_termAtoms_crossed] at hψ ⊢
    exact ⟨hψ.1, hψ.2.1, hψ.2.2.imp (fun h ↦ hpq h) (fun h ↦ hpq h)⟩

/-- Sparse Crossing of `a` into `b` enforces `a ≤ b` whenever each `U φ ⊆ termAtoms b`. -/
theorem sparseCrossingModel_le (M : AtomizedModel C A) {a b : FreeSemilatSup C} {U : A → Set A}
    (hsub : ∀ φ ∈ M.discriminant a b, U φ ⊆ M.termAtoms b) :
    (sparseCrossingModel M a b U).modelLe a b := by
  rw [AtomizedModel.modelLe_iff]; rintro (γ | ⟨φ, ε⟩) hψ
  · rw [mem_sparseCrossingModel_termAtoms_untouched] at hψ ⊢
    exact ⟨hψ.1, by_contra fun hn ↦ hψ.1 ((AtomizedModel.mem_discriminant M).mpr ⟨hψ.2, hn⟩)⟩
  · rw [mem_sparseCrossingModel_termAtoms_crossed] at hψ ⊢
    exact ⟨hψ.1, hψ.2.1, Or.inr (hsub φ hψ.1 hψ.2.1)⟩

/-- `M` is always as free or freer than `sparseCrossingModel M d e U`. -/
theorem sparseCrossingModel_isFreer (M : AtomizedModel C A) (d e : FreeSemilatSup C)
    (U : A → Set A) : IsFreer M.constAtoms (sparseCrossingModel M d e U).constAtoms := by
  rw [isFreer_iff_pos]; intro a b hab; rw [← AtomizedModel.modelLe_iff_satisfiesPos] at hab ⊢
  exact sparseCrossingModel_preserves_pos M U hab

/-- **Theorem 6(i) (Sparse Crossing)** (Appendix B, `main.tex:6867-6870`,
`label: crossingFree`): if `¬ M.modelLe d e` and each `U φ ⊆ M.termAtoms e` for
`φ ∈ M.discriminant d e`, then `sparseCrossingModel M d e U` is strictly less free than `M`. -/
theorem sparseCrossingFree_strictlyLessFree (M : AtomizedModel C A) {d e : FreeSemilatSup C}
    {U : A → Set A} (hne : ¬ M.modelLe d e)
    (hsub : ∀ φ ∈ M.discriminant d e, U φ ⊆ M.termAtoms e) :
    IsStrictlyFreer M.constAtoms (sparseCrossingModel M d e U).constAtoms := by
  rw [IsStrictlyFreer_def]; refine ⟨sparseCrossingModel_isFreer M d e U, d, e, ?_, ?_⟩
  · rwa [satisfiesNeg_iff, ← SatisfiesPos_def, ← AtomizedModel.modelLe_iff_satisfiesPos]
  · rw [← AtomizedModel.modelLe_iff_satisfiesPos]; exact sparseCrossingModel_le M hsub

private def sparseMasterAdj (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (U : A → Set A) : MasterVertex C (FullCrossAtom A) → MasterVertex C (FullCrossAtom A) → Prop
  | .term s, .term t => S.mReach (.term s) (.term t)
  | .atom (.untouched γ), .term t =>
      γ ∉ S.GLa (.term a) \ S.GLa (.term b) ∧ S.mReach (.atom γ) (.term t)
  | .atom (.crossed φ ε), .term t =>
      φ ∈ S.GLa (.term a) \ S.GLa (.term b) ∧ ε ∈ U φ ∧
        (S.mReach (.atom φ) (.term t) ∨ S.mReach (.atom ε) (.term t))
  | _, _ => False

private def sparseDualAdj (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C)
    (U : A → Set A) : DualVertex C (FullCrossAtom A) B → DualVertex C (FullCrossAtom A) B → Prop
  | .atom ζ, .dual (.term t) => S.dReach (.atom ζ) (.dual (.term t))
  | .atom ζ, .dual (.atom (.untouched γ)) =>
      γ ∉ S.GLa (.term a) \ S.GLa (.term b) ∧ S.dReach (.atom ζ) (.dual (.atom γ))
  | .atom ζ, .dual (.atom (.crossed φ ε)) =>
      φ ∈ S.GLa (.term a) \ S.GLa (.term b) ∧ ε ∈ U φ ∧
        (S.dReach (.atom ζ) (.dual (.atom φ)) ∨ S.dReach (.atom ζ) (.dual (.atom ε)))
  | .dual (.term t), .dual (.term s) => S.mReach (.term s) (.term t)
  | .dual (.term t), .dual (.atom (.untouched γ)) =>
      γ ∉ S.GLa (.term a) \ S.GLa (.term b) ∧ S.mReach (.atom γ) (.term t)
  | .dual (.term t), .dual (.atom (.crossed φ ε)) =>
      φ ∈ S.GLa (.term a) \ S.GLa (.term b) ∧ ε ∈ U φ ∧
        (S.mReach (.atom φ) (.term t) ∨ S.mReach (.atom ε) (.term t))
  | _, _ => False

/-- Post-deletion `AlgebraGraphSystem` induced by Sparse Crossing of `a` into `b` with cover `U`
(Algorithm 3, `main.tex:7009-7032`). -/
def sparseCrossingSystem (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) (U : A → Set A) :
    AlgebraGraphSystem C (FullCrossAtom A) B where
  masterGraph := { Adj := sparseMasterAdj S a b U }
  dualGraph := { Adj := sparseDualAdj S a b U }

private lemma sparseCrossingSystem_mReach_atom_term_iff (S : AlgebraGraphSystem C A B)
    (a b : FreeSemilatSup C) (U : A → Set A) (ψ : FullCrossAtom A) (t : FreeSemilatSup C) :
    (sparseCrossingSystem S a b U).mReach (.atom ψ) (.term t) ↔
      sparseMasterAdj S a b U (.atom ψ) (.term t) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [AlgebraGraphSystem.mReach_def]; exact .single h⟩
  have hinv : ∀ z, (sparseCrossingSystem S a b U).mReach (.atom ψ) z →
      match z with
      | .atom ψ' => ψ' = ψ
      | .term r => sparseMasterAdj S a b U (.atom ψ) (.term r) := by
    intro z hz; rw [AlgebraGraphSystem.mReach_def] at hz
    induction hz with
    | refl => rfl
    | @tail mid w _ hstep ih =>
      cases mid with
      | atom ψ' => cases w with
        | atom _ => cases ψ' <;> exact False.elim hstep
        | term _ => dsimp only at ih ⊢; subst ih; exact hstep
      | term _ => cases w with
        | atom _ => exact False.elim hstep
        | term _ =>
          dsimp only at ih ⊢; dsimp only [sparseCrossingSystem, sparseMasterAdj] at hstep
          cases ψ <;> dsimp only [sparseMasterAdj] at ih ⊢ <;>
            simp only [AlgebraGraphSystem.mReach_def] at hstep ih ⊢
          · exact ⟨ih.1, .trans ih.2 hstep⟩
          · exact ⟨ih.1, ih.2.1, ih.2.2.imp (.trans · hstep) (.trans · hstep)⟩
  exact hinv (.term t) h

private lemma sparseCrossingSystem_dualGLa_atom_iff {S : AlgebraGraphSystem C A B}
    (hS : S.IsValid) (a b : FreeSemilatSup C) (U : A → Set A) (ζ : B) (ψ : FullCrossAtom A) :
    ζ ∈ (sparseCrossingSystem S a b U).dualGLa (.dual (.atom ψ)) ↔
      match ψ with
      | .untouched γ =>
          γ ∉ S.GLa (.term a) \ S.GLa (.term b) ∧ ζ ∈ S.dualGLa (.dual (.atom γ))
      | .crossed φ ε =>
          φ ∈ S.GLa (.term a) \ S.GLa (.term b) ∧ ε ∈ U φ ∧
            (ζ ∈ S.dualGLa (.dual (.atom φ)) ∨ ζ ∈ S.dualGLa (.dual (.atom ε))) := by
  have h1 : (sparseCrossingSystem S a b U).dReach (.atom ζ) (.dual (.atom ψ)) ↔
      sparseDualAdj S a b U (.atom ζ) (.dual (.atom ψ)) := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [AlgebraGraphSystem.dReach_def]; exact .single h⟩
    have hinv : ∀ v, (sparseCrossingSystem S a b U).dReach (.atom ζ) v →
        match v with
        | .atom ζ' => ζ' = ζ
        | .dual (.term t) => S.dReach (.atom ζ) (.dual (.term t))
        | .dual (.atom χ) => sparseDualAdj S a b U (.atom ζ) (.dual (.atom χ)) := by
      intro v hv; rw [AlgebraGraphSystem.dReach_def] at hv
      induction hv with
      | refl => rfl
      | @tail mid w _ hstep ih =>
        cases mid with
        | atom _ => cases w with
          | atom _ => exact False.elim hstep
          | dual y => cases y <;> (dsimp only at ih ⊢; subst ih; exact hstep)
        | dual x => cases x with
          | atom ψ' => cases ψ' <;> exact False.elim hstep
          | term s =>
            have tr {z} (h : S.mReach z (.term s))
                (ih' : S.dReach (.atom ζ) (.dual (.term s))) : S.dReach (.atom ζ) (.dual z) := by
              have hm := S.mReach_dual hS h
              rw [AlgebraGraphSystem.dReach_def] at ih' hm ⊢; exact .trans ih' hm
            cases w with
            | atom _ => exact False.elim hstep
            | dual y =>
              dsimp only at ih ⊢; dsimp only [sparseCrossingSystem, sparseDualAdj] at hstep
              cases y with
              | term _ => exact tr hstep ih
              | atom ψ' => cases ψ' with
                | untouched _ => exact ⟨hstep.1, tr hstep.2 ih⟩
                | crossed _ _ => exact ⟨hstep.1, hstep.2.1, hstep.2.2.imp (tr · ih) (tr · ih)⟩
    exact hinv (.dual (.atom ψ)) h
  rw [AlgebraGraphSystem.mem_dualGLa, h1]
  cases ψ <;> simp only [sparseDualAdj, AlgebraGraphSystem.mem_dualGLa]

/-- `sparseCrossingSystem` preserves `AlgebraGraphSystem.IsValid`. -/
theorem sparseCrossingSystem_isValid {S : AlgebraGraphSystem C A B} (hS : S.IsValid)
    (a b : FreeSemilatSup C) (U : A → Set A) : (sparseCrossingSystem S a b U).IsValid where
  const_to_term c t hct := by
    have h := hS.const_to_term c t hct; rw [MasterVertex.const_def] at h ⊢
    rw [AlgebraGraphSystem.mReach_def]; exact .single h
  atom_to_term_iff ψ t := by
    simp only [MasterVertex.const_def, sparseCrossingSystem_mReach_atom_term_iff, sparseMasterAdj]
    cases ψ with
    | untouched γ =>
      simp only [hS.atom_to_term_iff γ t, MasterVertex.const_def]
      exact ⟨fun ⟨hn, c, hc, h⟩ ↦ ⟨c, hc, hn, h⟩, fun ⟨c, hc, hn, h⟩ ↦ ⟨hn, c, hc, h⟩⟩
    | crossed φ ε =>
      simp only [hS.atom_to_term_iff φ t, hS.atom_to_term_iff ε t, MasterVertex.const_def]
      exact ⟨fun ⟨hφ, hε, h⟩ ↦ h.elim (fun ⟨c, hc, hr⟩ ↦ ⟨c, hc, hφ, hε, Or.inl hr⟩)
          (fun ⟨c, hc, hr⟩ ↦ ⟨c, hc, hφ, hε, Or.inr hr⟩),
        fun ⟨c, hc, hφ, hε, h⟩ ↦ ⟨hφ, hε, h.elim (fun hr ↦ Or.inl ⟨c, hc, hr⟩)
          (fun hr ↦ Or.inr ⟨c, hc, hr⟩)⟩⟩
  reverse_edge x y hxy := by
    rw [AlgebraGraphSystem.dReach_def]; refine .single ?_
    cases x with
    | term _ => cases y with | term _ => exact hxy | atom _ => exact False.elim hxy
    | atom ψ =>
      cases y with | term _ => cases ψ <;> exact hxy | atom _ => cases ψ <;> exact False.elim hxy

/-- The atomized model underlying `sparseCrossingSystem S a b U` equals
`sparseCrossingModel S.toAtomizedModel a b U`. -/
theorem sparseCrossingSystem_toAtomizedModel {S : AlgebraGraphSystem C A B} (hS : S.IsValid)
    (a b : FreeSemilatSup C) (U : A → Set A) :
    (sparseCrossingSystem S a b U).toAtomizedModel =
      sparseCrossingModel S.toAtomizedModel a b U := by
  ext c ψ; rw [AlgebraGraphSystem.toAtomizedModel_constAtoms, AlgebraGraphSystem.mem_GLa,
    MasterVertex.const_def, sparseCrossingSystem_mReach_atom_term_iff]
  cases ψ <;> (
    dsimp only [sparseMasterAdj]
    simp only [mem_sparseCrossingModel_constAtoms_untouched,
      mem_sparseCrossingModel_constAtoms_crossed, AlgebraGraphSystem.toAtomizedModel_constAtoms,
      AlgebraGraphSystem.mem_GLa, MasterVertex.const_def, ← S.toAtomizedModel_termAtoms hS a,
      ← S.toAtomizedModel_termAtoms hS b, AtomizedModel.discriminant_def])

/-- Under `IsSparseCrossingCover`, Sparse Crossing preserves the trace of every term
(`main.tex:2845`, `2901`). -/
theorem sparseCrossingSystem_preserves_trace {S : AlgebraGraphSystem C A B} (hS : S.IsValid)
    {a b : FreeSemilatSup C} {U : A → Set A} (hU : IsSparseCrossingCover S a b U)
    (t : FreeSemilatSup C) :
    (sparseCrossingSystem S a b U).trace (.term t) = S.trace (.term t) := by
  ext ζ; simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
    sparseCrossingSystem_mReach_atom_term_iff, sparseCrossingSystem_dualGLa_atom_iff hS]
  constructor
  · intro h φ hφ; by_cases hφdisc : φ ∈ S.GLa (.term a) \ S.GLa (.term b)
    · have hmem : ζ ∈ ⋂ ε ∈ U φ,
          (S.dualGLa (.dual (.atom φ)) ∪ S.dualGLa (.dual (.atom ε))) :=
        Set.mem_iInter₂.mpr fun ε hε ↦ (h (.crossed φ ε) ⟨hφdisc, hε, Or.inl hφ⟩).2.2
      rwa [(hU φ hφdisc).2] at hmem
    · exact (h (.untouched φ) ⟨hφdisc, hφ⟩).2
  · rintro h (γ | ⟨φ, ε⟩) hψ
    · exact ⟨hψ.1, h γ hψ.2⟩
    · exact ⟨hψ.1, hψ.2.1, hψ.2.2.imp (h φ) (h ε)⟩

/-- Under `IsSparseCrossingCover`, Sparse Crossing preserves all trace constraints. -/
theorem sparseCrossingSystem_preserves_traceConstraints {S : AlgebraGraphSystem C A B}
    (hS : S.IsValid) {a b : FreeSemilatSup C} {U : A → Set A}
    (hU : IsSparseCrossingCover S a b U) (R : RelSet C) :
    (sparseCrossingSystem S a b U).HasTraceConstraints R ↔ S.HasTraceConstraints R := by
  simp only [AlgebraGraphSystem.hasTraceConstraints_def _ R,
    AlgebraGraphSystem.hasPosTraceConstraints_def _ R,
    AlgebraGraphSystem.hasNegTraceConstraints_def _ R, sparseCrossingSystem_preserves_trace hS hU]

/-- Sparse Crossing with a trace-preserving cover preserves all negative relations protected by
negative trace constraints (`main.tex:2880`, `2897`). -/
theorem sparseCrossing_preserves_neg {S : AlgebraGraphSystem C A B} (hS : S.IsValid)
    {a b : FreeSemilatSup C} {U : A → Set A} (hU : IsSparseCrossingCover S a b U)
    {R : RelSet C} (hneg : S.HasNegTraceConstraints R) {r : OrderRel C} (hr : r ∈ R.neg) :
    ¬ (sparseCrossingModel S.toAtomizedModel a b U).modelLe r.1 r.2 := by
  rw [← sparseCrossingSystem_toAtomizedModel hS a b U]
  refine (sparseCrossingSystem S a b U).neg_relation_protected_of_trace
    (sparseCrossingSystem_isValid hS a b U) ?_ hr
  simpa only [AlgebraGraphSystem.hasNegTraceConstraints_def,
    sparseCrossingSystem_preserves_trace hS hU] using hneg

/-- Greedy loop of Algorithm 3 (Appendix C, `main.tex:7012-7023`) for a single discriminant atom
`φ`, filtering candidates from `bList` until `Δ` empties. -/
noncomputable def sparseCrossingGreedyList (S : AlgebraGraphSystem C A B) (φ : A)
    (U : Finset A) : List A → Finset A
  | [] => U
  | ε :: rest => by
      classical
      exact
        let Δ : Set B :=
          {ζ | ζ ∉ S.dualGLa (.dual (.atom φ)) ∧ ∀ α ∈ U, ζ ∈ S.dualGLa (.dual (.atom α))}
        if (Δ ∩ S.dualGLa (.dual (.atom ε))) ≠ Δ ∨ (Δ = ∅ ∧ U = ∅) then
          sparseCrossingGreedyList S φ (insert ε U) rest
        else sparseCrossingGreedyList S φ U rest

private lemma sparseCrossingGreedyList_monotone (S : AlgebraGraphSystem C A B) (φ : A)
    (U : Finset A) (l : List A) : U ⊆ sparseCrossingGreedyList S φ U l := by
  classical
  induction l generalizing U with
  | nil => exact Finset.Subset.rfl
  | cons ε rest ih =>
    rw [sparseCrossingGreedyList.eq_2]; split_ifs
    exacts [Finset.Subset.trans (Finset.subset_insert ε U) (ih _), ih U]

private lemma sparseCrossingGreedyList_subset (S : AlgebraGraphSystem C A B) (φ : A)
    (U : Finset A) (l : List A) :
    (sparseCrossingGreedyList S φ U l : Set A) ⊆ (U : Set A) ∪ {ε | ε ∈ l} := by
  classical
  induction l generalizing U with
  | nil => rw [sparseCrossingGreedyList.eq_1]; exact fun _ ↦ Or.inl
  | cons ε rest ih =>
    rw [sparseCrossingGreedyList.eq_2]; split_ifs
    · refine Set.Subset.trans (ih (insert ε U)) fun x hx ↦ ?_
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff, Finset.mem_coe,
        List.mem_cons] at hx ⊢
      rcases hx with (rfl | hx) | hx
      exacts [Or.inr (Or.inl rfl), Or.inl hx, Or.inr (Or.inr hx)]
    · refine Set.Subset.trans (ih U) fun x hx ↦ ?_
      simp only [Set.mem_union, Finset.mem_coe, List.mem_cons] at hx ⊢; exact hx.imp_right Or.inr

private lemma sparseCrossingGreedyList_invariant (S : AlgebraGraphSystem C A B) (φ : A)
    (U : Finset A) (l : List A) {ζ : B} (hζφ : ζ ∉ S.dualGLa (.dual (.atom φ)))
    (hζU : ∀ α ∈ sparseCrossingGreedyList S φ U l, ζ ∈ S.dualGLa (.dual (.atom α))) :
    ∀ ε ∈ l, ζ ∈ S.dualGLa (.dual (.atom ε)) := by
  classical
  induction l generalizing U with
  | nil => intro _ hε; simp at hε
  | cons ε rest ih =>
    rw [sparseCrossingGreedyList.eq_2] at hζU; intro x hx; rw [List.mem_cons] at hx
    split_ifs at hζU with hcond
    · rcases hx with rfl | hx
      · exact hζU x (sparseCrossingGreedyList_monotone S φ (insert x U) rest
          (Finset.mem_insert_self x U))
      · exact ih (insert ε U) hζU x hx
    · rcases hx with rfl | hx
      · by_contra hnot; apply hcond; left; intro heq
        have hmem : ζ ∈ ({z | z ∉ S.dualGLa (.dual (.atom φ)) ∧
            ∀ α ∈ U, z ∈ S.dualGLa (.dual (.atom α))} ∩ S.dualGLa (.dual (.atom x))) := by
          rw [heq]
          exact ⟨hζφ, fun α hα ↦ hζU α (sparseCrossingGreedyList_monotone S φ U rest hα)⟩
        exact hnot hmem.2
      · exact ih U hζU x hx

/-- Correctness of Algorithm 3 (Appendix C, `main.tex:7009-7032`). -/
theorem sparseCrossingGreedyList_isSparseCrossingCover (S : AlgebraGraphSystem C A B)
    {a b : FreeSemilatSup C} (htr : S.trace (.term b) ⊆ S.trace (.term a)) (bList : List A)
    (hb : ∀ ε, ε ∈ bList ↔ ε ∈ S.GLa (.term b)) :
    IsSparseCrossingCover S a b (fun φ ↦ (sparseCrossingGreedyList S φ ∅ bList : Set A)) := by
  intro φ hφ; refine ⟨?_, ?_⟩
  · refine Set.Subset.trans (sparseCrossingGreedyList_subset S φ ∅ bList) ?_
    simp only [Finset.coe_empty, Set.empty_union]; exact fun ε hε ↦ (hb ε).mp hε
  · ext ζ; simp only [Set.mem_iInter, Set.mem_union, Finset.mem_coe]
    refine ⟨fun h ↦ by_contra fun hnot ↦ ?_, fun h _ _ ↦ Or.inl h⟩
    have hζU : ∀ α ∈ sparseCrossingGreedyList S φ ∅ bList, ζ ∈ S.dualGLa (.dual (.atom α)) :=
      fun α hα ↦ (h α hα).resolve_left hnot
    have hζb : ζ ∈ S.trace (.term b) := AlgebraGraphSystem.mem_trace.mpr fun ε hε ↦
      sparseCrossingGreedyList_invariant S φ ∅ bList hnot hζU ε ((hb ε).mpr hε)
    exact hnot ((AlgebraGraphSystem.mem_trace.mp (htr hζb)) φ hφ.1)

/-- Iterated atom universe for constructing the freest model over a finite list of positive
relations (`main.tex:5964-5968`). -/
@[expose] def CrossIterAtom (C : Type u) : ℕ → Type u
  | 0 => C | n + 1 => FullCrossAtom (CrossIterAtom C n)

/-- Initial free atomized model assigning one distinct atom to each constant (`main.tex:5964`).
-/
def initialFreeModel (C : Type u) : AtomizedModel C C where
  constAtoms c := {c}

@[simp, grind =]
lemma initialFreeModel_constAtoms (C : Type u) (c : C) :
    (initialFreeModel C).constAtoms c = {c} := by unfold initialFreeModel; rfl

@[simp, grind =]
lemma initialFreeModel_termAtoms (C : Type u) (t : FreeSemilatSup C) :
    (initialFreeModel C).termAtoms t = t.toSet := by
  ext c; simp only [AtomizedModel.mem_termAtoms, initialFreeModel_constAtoms,
    Set.mem_singleton_iff, FreeSemilatSup.mem_toSet]
  exact ⟨fun ⟨c', hc', heq⟩ ↦ heq ▸ hc', fun hc ↦ ⟨c, hc, rfl⟩⟩

@[grind =]
lemma initialFreeModel_modelLe_iff (C : Type u) (a b : FreeSemilatSup C) :
    (initialFreeModel C).modelLe a b ↔ a ≤ b := by
  rw [AtomizedModel.modelLe_iff, initialFreeModel_termAtoms, initialFreeModel_termAtoms]; rfl

/-- Iterative Full-Crossing freest model over a finite list of positive relations `L`
(`main.tex:5964-5968`). -/
def freestPosModel : (L : List (OrderRel C)) → AtomizedModel C (CrossIterAtom C L.length)
  | [] => initialFreeModel C | r :: L => fullCrossingModel (freestPosModel L) r.1 r.2

/-- Every positive relation in `L` holds in `freestPosModel L`. -/
theorem freestPosModel_models_mem (L : List (OrderRel C)) :
    ∀ r ∈ L, (freestPosModel L).modelLe r.1 r.2 := by
  induction L with
  | nil => intro _ hr; simp at hr
  | cons r₀ L ih =>
    intro r hr; rw [List.mem_cons] at hr; rw [freestPosModel.eq_2]
    exact hr.elim (fun h ↦ h ▸ fullCrossingModel_le (freestPosModel L) r₀.1 r₀.2)
      (fun h ↦ fullCrossingModel_preserves_pos (freestPosModel L) (ih r h))

/-- Exact semantic characterization of the freest memorizing model (`main.tex:5968`):
`freestPosModel L` models `a ≤ b` if and only if `{r | r ∈ L}` entails `(a, b)`. -/
theorem freestPosModel_models_iff_entailsPos (L : List (OrderRel C)) (a b : FreeSemilatSup C) :
    (freestPosModel L).modelLe a b ↔ EntailsPos ⟨{r | r ∈ L}, ∅⟩ (a, b) := by
  induction L generalizing a b with
  | nil =>
    rw [freestPosModel.eq_1]; change (initialFreeModel C).modelLe a b ↔ _
    rw [initialFreeModel_modelLe_iff]; constructor
    · intro hab; rw [EntailsPos_def]; intro S _ _ eval _
      rw [satisfiesPos_iff]; exact evalTerm_mono eval hab
    · intro hent
      have hsat : SatisfiesRelSet (FreeSemilatSup.singleton (X := C))
          ⟨{r | r ∈ ([] : List (OrderRel C))}, ∅⟩ :=
        (satisfiesRelSet_iff _ _).mpr ⟨fun _ h ↦ by simp at h, fun _ h ↦ False.elim h⟩
      have hpos := hent.elim FreeSemilatSup.singleton hsat
      rwa [satisfiesPos_iff, evalTerm_def, evalTerm_def, FreeSemilatSup.lift_singleton_eq_id]
        at hpos
  | cons r₀ L ih =>
    rw [freestPosModel.eq_2]
    change (fullCrossingModel (freestPosModel L) r₀.1 r₀.2).modelLe a b ↔ _
    rw [crossingFree_models_iff_entailsPos]; constructor
    · intro hent; rw [EntailsPos_def]; intro S _ _ eval hsat; rw [satisfiesRelSet_iff] at hsat
      refine hent.elim eval ((satisfiesRelSet_iff _ _).mpr ⟨?_, fun _ h ↦ False.elim h⟩)
      rintro p (hp | rfl)
      · exact ((ih p.1 p.2).mp hp).elim eval ((satisfiesRelSet_iff _ _).mpr
          ⟨fun q hq ↦ hsat.1 q (List.mem_cons_of_mem _ hq), fun _ h ↦ False.elim h⟩)
      · exact hsat.1 r₀ List.mem_cons_self
    · intro hent; rw [EntailsPos_def]; intro S _ _ eval hsat; rw [satisfiesRelSet_iff] at hsat
      refine hent.elim eval ((satisfiesRelSet_iff _ _).mpr ⟨?_, fun _ h ↦ False.elim h⟩)
      rintro q hq; change q ∈ r₀ :: L at hq; rw [List.mem_cons] at hq
      exact hq.elim (fun h ↦ h ▸ hsat.1 r₀ (Or.inr rfl))
        (fun h ↦ hsat.1 q (Or.inl (freestPosModel_models_mem L q h)))

/-- `freestPosModel L` is as free or freer than every bounded join-semilattice model of `R`
whenever `{r | r ∈ L} ⊆ R.pos` (`main.tex:5964-5968`). -/
theorem freestPosModel_isFreer {S : Type v} [SemilatticeSup S] [OrderBot S]
    (L : List (OrderRel C)) {R : RelSet C} (hL : ∀ r ∈ L, r ∈ R.pos)
    (eval : C → S) (hsat : SatisfiesRelSet eval R) :
    IsFreer (freestPosModel L).constAtoms eval := by
  rw [isFreer_iff_pos]; intro a b hab
  rw [← AtomizedModel.modelLe_iff_satisfiesPos, freestPosModel_models_iff_entailsPos] at hab
  exact hab.elim eval ((satisfiesRelSet_iff eval ⟨{r | r ∈ L}, ∅⟩).mpr
    ⟨fun r hr ↦ ((satisfiesRelSet_iff _ _).mp hsat).1 r (hL r hr), fun _ h ↦ False.elim h⟩)

/-- If `R` is consistent and `L` enumerates `R.pos`, then `freestPosModel L` models all of `R`
(`main.tex:5964-5968`). -/
theorem freestPosModel_models_of_consistent (L : List (OrderRel C)) {R : RelSet C}
    (hL : ∀ r, r ∈ L ↔ r ∈ R.pos) (hcons : R.Consistent) : (freestPosModel L).Models R := by
  rw [RelSet.consistent_def] at hcons; rcases hcons with ⟨S, _, _, eval, hsat⟩
  have hfreer := freestPosModel_isFreer L (fun r hr ↦ (hL r).mp hr) eval hsat
  rw [AtomizedModel.models_iff]
  refine ⟨fun r hr ↦ freestPosModel_models_mem L r ((hL r).mpr hr), fun r hr hle ↦ ?_⟩
  rw [AtomizedModel.modelLe_iff_satisfiesPos] at hle; rw [IsFreer_def] at hfreer
  have hneg := hfreer r.1 r.2 (((satisfiesRelSet_iff _ _).mp hsat).2 r hr)
  rw [satisfiesNeg_iff, ← satisfiesPos_iff] at hneg; exact hneg hle

end SparseAndFreest

/-! ### 4. Algorithms 4 and 5 (Trace and Dual Reduction) -/

section Reductions

variable {C : Type u} {A : Type v} {B : Type w}

private lemma mReach_pullback {α : Type*} (S : AlgebraGraphSystem C A B)
    (f : α → MasterVertex C A) {x y : α} :
    Relation.ReflTransGen (fun u v ↦ S.mReach (f u) (f v)) x y ↔ S.mReach (f x) (f y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  induction h with
  | refl => rw [AlgebraGraphSystem.mReach_def]
  | tail _ hs ih => rw [AlgebraGraphSystem.mReach_def] at ih hs ⊢; exact .trans ih hs

private lemma dReach_pullback {α : Type*} (S : AlgebraGraphSystem C A B)
    (f : α → DualVertex C A B) {x y : α} :
    Relation.ReflTransGen (fun u v ↦ S.dReach (f u) (f v)) x y ↔ S.dReach (f x) (f y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .single h⟩
  induction h with
  | refl => rw [AlgebraGraphSystem.dReach_def]
  | tail _ hs ih => rw [AlgebraGraphSystem.dReach_def] at ih hs ⊢; exact .trans ih hs

private def liftMasterSub {Q : Set A} : MasterVertex C {φ : A // φ ∈ Q} → MasterVertex C A
  | .term t => .term t | .atom φ => .atom φ.1

private def liftDualSub {Q : Set A} : DualVertex C {φ : A // φ ∈ Q} B → DualVertex C A B
  | .dual x => .dual (liftMasterSub x) | .atom ζ => .atom ζ

/-- Induced transitively closed subgraph system obtained by deleting all master atoms in `A \ Q`
(`main.tex:4541`, `7054`). -/
def restrictMasterAtoms (S : AlgebraGraphSystem C A B) (Q : Set A) :
    AlgebraGraphSystem C {φ : A // φ ∈ Q} B where
  masterGraph := { Adj x y := S.mReach (liftMasterSub x) (liftMasterSub y) }
  dualGraph := { Adj u v := S.dReach (liftDualSub u) (liftDualSub v) }

private lemma restrictMasterAtoms_mReach_iff (S : AlgebraGraphSystem C A B) (Q : Set A)
    (x y : MasterVertex C {φ : A // φ ∈ Q}) : (restrictMasterAtoms S Q).mReach x y ↔
      S.mReach (liftMasterSub x) (liftMasterSub y) := by
  rw [AlgebraGraphSystem.mReach_def]; exact mReach_pullback S liftMasterSub

private lemma restrictMasterAtoms_dReach_iff (S : AlgebraGraphSystem C A B) (Q : Set A)
    (u v : DualVertex C {φ : A // φ ∈ Q} B) : (restrictMasterAtoms S Q).dReach u v ↔
      S.dReach (liftDualSub u) (liftDualSub v) := by
  rw [AlgebraGraphSystem.dReach_def]; exact dReach_pullback S liftDualSub

/-- `restrictMasterAtoms` preserves `AlgebraGraphSystem.IsValid`. -/
theorem restrictMasterAtoms_isValid {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (Q : Set A) :
    (restrictMasterAtoms S Q).IsValid where
  const_to_term c t hct := by
    rw [MasterVertex.const_def]; exact (restrictMasterAtoms_mReach_iff S Q _ _).mpr
      (by rw [liftMasterSub, ← MasterVertex.const_def]; exact hS.const_to_term c t hct)
  atom_to_term_iff φ t := by
    simp only [restrictMasterAtoms_mReach_iff, MasterVertex.const_def, liftMasterSub]
    simpa only [MasterVertex.const_def] using hS.atom_to_term_iff φ.1 t
  reverse_edge x y hxy := (restrictMasterAtoms_dReach_iff S Q _ _).mpr (S.mReach_dual hS hxy)

/-- Trace of `x` computed using only the subset `Q` of master atoms (`main.tex:4541`, `7044`). -/
def subModelTrace (S : AlgebraGraphSystem C A B) (Q : Set A) (x : MasterVertex C A) : Set B :=
  ⋂ φ ∈ S.GLa x ∩ Q, S.dualGLa (.dual (.atom φ))

lemma subModelTrace_def (S : AlgebraGraphSystem C A B) (Q : Set A) (x : MasterVertex C A) :
    subModelTrace S Q x = ⋂ φ ∈ S.GLa x ∩ Q, S.dualGLa (.dual (.atom φ)) := by rfl

private lemma trace_subset_subModelTrace (S : AlgebraGraphSystem C A B) (Q : Set A)
    (x : MasterVertex C A) : S.trace x ⊆ subModelTrace S Q x := fun _ hζ ↦
  Set.mem_iInter₂.mpr fun φ hφ ↦ (AlgebraGraphSystem.mem_trace.mp hζ) φ hφ.1

/-- The trace of any term `t` in `restrictMasterAtoms S Q` equals `subModelTrace S Q (.term t)`.
-/
theorem restrictMasterAtoms_trace_term (S : AlgebraGraphSystem C A B) (Q : Set A)
    (t : FreeSemilatSup C) :
    (restrictMasterAtoms S Q).trace (.term t) = subModelTrace S Q (.term t) := by
  ext ζ; simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
    AlgebraGraphSystem.mem_dualGLa, restrictMasterAtoms_mReach_iff,
    restrictMasterAtoms_dReach_iff, subModelTrace_def, Set.mem_iInter₂, Set.mem_inter_iff]
  exact ⟨fun h φ ⟨hφt, hφQ⟩ ↦ h ⟨φ, hφQ⟩ hφt, fun h φ hφt ↦ h φ.1 ⟨hφt, φ.2⟩⟩

/-- Deleting atoms preserves all positive order relations (`main.tex:4539`). -/
theorem restrictMasterAtoms_preserves_pos {S : AlgebraGraphSystem C A B} (hS : S.IsValid)
    (Q : Set A) {a b : FreeSemilatSup C} (hab : S.toAtomizedModel.modelLe a b) :
    (restrictMasterAtoms S Q).toAtomizedModel.modelLe a b := by
  simp only [AtomizedModel.modelLe_iff, S.toAtomizedModel_termAtoms hS,
    (restrictMasterAtoms S Q).toAtomizedModel_termAtoms (restrictMasterAtoms_isValid hS Q)]
    at hab ⊢
  intro φ hφ; rw [AlgebraGraphSystem.mem_GLa, restrictMasterAtoms_mReach_iff] at hφ ⊢
  exact AlgebraGraphSystem.mem_GLa.mp (hab (AlgebraGraphSystem.mem_GLa.mpr hφ))

/-- If `Q` preserves constant traces, then `restrictMasterAtoms S Q` preserves all term traces
(`main.tex:4539`). -/
theorem restrictMasterAtoms_preserves_trace_of_const {S : AlgebraGraphSystem C A B}
    (hS : S.IsValid) {Q : Set A}
    (hconst : ∀ c : C, subModelTrace S Q (.const c) = S.trace (.const c))
    (t : FreeSemilatSup C) :
    (restrictMasterAtoms S Q).trace (.term t) = S.trace (.term t) := by
  ext ζ; simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
    AlgebraGraphSystem.mem_dualGLa]; constructor
  · intro h φ hφt; rcases (hS.atom_to_term_iff φ t).mp hφt with ⟨c, hct, hφc⟩
    have hc_tr : ζ ∈ S.trace (.const c) := by
      rw [← hconst c, subModelTrace_def, Set.mem_iInter₂]; intro ψ ⟨hψc, hψQ⟩
      have hd := h ⟨ψ, hψQ⟩ ((restrictMasterAtoms_mReach_iff S Q _ _).mpr
        ((hS.atom_to_term_iff ψ t).mpr ⟨c, hct, AlgebraGraphSystem.mem_GLa.mp hψc⟩))
      rw [restrictMasterAtoms_dReach_iff] at hd; exact AlgebraGraphSystem.mem_dualGLa.mpr hd
    exact AlgebraGraphSystem.mem_dualGLa.mp
      ((AlgebraGraphSystem.mem_trace.mp hc_tr) φ (AlgebraGraphSystem.mem_GLa.mpr hφc))
  · intro h φ hφt; rw [restrictMasterAtoms_mReach_iff] at hφt
    rw [restrictMasterAtoms_dReach_iff]; exact h φ.1 hφt

/-- Constant-trace preservation entails full trace-constraint preservation in
`restrictMasterAtoms S Q`. -/
theorem restrictMasterAtoms_preserves_traceConstraints {S : AlgebraGraphSystem C A B}
    (hS : S.IsValid) {Q : Set A} (hc : ∀ c : C, subModelTrace S Q (.const c) = S.trace (.const c))
    (R : RelSet C) : (restrictMasterAtoms S Q).HasTraceConstraints R ↔ S.HasTraceConstraints R := by
  simp only [AlgebraGraphSystem.hasTraceConstraints_def _ R,
    AlgebraGraphSystem.hasPosTraceConstraints_def _ R,
    AlgebraGraphSystem.hasNegTraceConstraints_def _ R,
    restrictMasterAtoms_preserves_trace_of_const hS hc]

private noncomputable def traceExcess [Finite B] (S : AlgebraGraphSystem C A B) (c : C)
    (Q : Finset A) : Finset B := by
  classical
  exact Set.finite_univ.toFinset.filter (fun ζ ↦
    (∀ φ ∈ S.GLa (.const c) ∩ (Q : Set A), ζ ∈ S.dualGLa (.dual (.atom φ))) ∧
      ζ ∉ S.trace (.const c))

private lemma mem_traceExcess_iff [Finite B] (S : AlgebraGraphSystem C A B) (c : C)
    (Q : Finset A) (ζ : B) :
    ζ ∈ traceExcess S c Q ↔
      ζ ∈ subModelTrace S (Q : Set A) (.const c) ∧ ζ ∉ S.trace (.const c) := by
  classical
  unfold traceExcess; rw [subModelTrace_def]
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_univ, true_and, Set.mem_iInter₂]

/-- Inner greedy loop of Algorithm 4 (Appendix C, `main.tex:7047-7052`) for a constant `c`. -/
noncomputable def traceReductionConst [Finite B] (S : AlgebraGraphSystem C A B) (c : C)
    (Q : Finset A) : Finset A :=
  if hne : (traceExcess S c Q).Nonempty then
    have hξ : hne.choose ∉ S.trace (.const c) :=
      ((mem_traceExcess_iff S c Q hne.choose).mp hne.choose_spec).2
    have hφ : ∃ φ ∈ S.GLa (.const c), hne.choose ∉ S.dualGLa (.dual (.atom φ)) := by
      by_contra hnot; push Not at hnot; exact hξ (AlgebraGraphSystem.mem_trace.mpr hnot)
    traceReductionConst S c (by classical exact insert hφ.choose Q)
  else Q
termination_by (traceExcess S c Q).card
decreasing_by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun ζ hζ ↦ ?_, fun heq ↦ ?_⟩)
  · rw [mem_traceExcess_iff, subModelTrace_def, Set.mem_iInter₂] at hζ ⊢
    exact ⟨fun ψ ⟨hψc, hψQ⟩ ↦ hζ.1 ψ ⟨hψc, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hψQ)⟩,
      hζ.2⟩
  · have hmem : hne.choose ∈ traceExcess S c (insert hφ.choose Q) :=
      (Finset.ext_iff.mp heq hne.choose).mpr hne.choose_spec
    rw [mem_traceExcess_iff, subModelTrace_def, Set.mem_iInter₂] at hmem
    exact hφ.choose_spec.2 (hmem.1 hφ.choose
      ⟨hφ.choose_spec.1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩)

private lemma traceReductionConst_mono [Finite B] (S : AlgebraGraphSystem C A B) (c : C)
    (Q : Finset A) : Q ⊆ traceReductionConst S c Q := by
  classical
  fun_induction traceReductionConst S c Q with
  | case1 _ _ _ _ ih => exact Finset.Subset.trans (Finset.subset_insert _ _) ih
  | case2 _ _ => exact Finset.Subset.rfl

/-- Loop invariant of `traceReductionConst` (`main.tex:7047-7052`): `W_c = Tr(c)`. -/
theorem traceReductionConst_spec [Finite B] (S : AlgebraGraphSystem C A B) (c : C)
    (Q : Finset A) :
    subModelTrace S (traceReductionConst S c Q : Set A) (.const c) = S.trace (.const c) := by
  fun_induction traceReductionConst S c Q with
  | case1 _ _ _ _ ih => exact ih
  | case2 Q hne =>
    exact Set.Subset.antisymm (fun ζ hζ ↦ by_contra fun hnot ↦
      hne ⟨ζ, (mem_traceExcess_iff S c Q ζ).mpr ⟨hζ, hnot⟩⟩)
      (trace_subset_subModelTrace S (Q : Set A) (.const c))

private noncomputable def traceReductionList [Finite B] (S : AlgebraGraphSystem C A B)
    (Q : Finset A) : List C → Finset A
  | [] => Q | c :: rest => traceReductionList S (traceReductionConst S c Q) rest

private lemma traceReductionList_mono [Finite B] (S : AlgebraGraphSystem C A B) (Q : Finset A)
    (cs : List C) : Q ⊆ traceReductionList S Q cs := by
  induction cs generalizing Q with
  | nil => exact Finset.Subset.rfl
  | cons c rest ih => exact Finset.Subset.trans (traceReductionConst_mono S c Q) (ih _)

private lemma traceReductionList_spec [Finite B] (S : AlgebraGraphSystem C A B) (Q : Finset A)
    (cs : List C) :
    ∀ c ∈ cs, subModelTrace S (traceReductionList S Q cs : Set A) (.const c) =
      S.trace (.const c) := by
  induction cs generalizing Q with
  | nil => intro _ hc; simp at hc
  | cons c₀ rest ih =>
    intro c hc; rw [List.mem_cons] at hc; rcases hc with rfl | hc
    · refine Set.Subset.antisymm (fun ζ hζ ↦ ?_) (trace_subset_subModelTrace S _ (.const c))
      rw [subModelTrace_def, Set.mem_iInter₂] at hζ
      rw [← traceReductionConst_spec S c Q, subModelTrace_def, Set.mem_iInter₂]
      exact fun φ ⟨hφc, hφQ⟩ ↦ hζ φ ⟨hφc, traceReductionList_mono S _ rest hφQ⟩
    · exact ih (traceReductionConst S c₀ Q) c hc

/-- Algorithm 4 (Appendix C, `main.tex:7036-7057`): greedy trace-preserving atom-set reduction
over finite constants `C` and finite dual atoms `B`. -/
noncomputable def traceReduction [Finite C] [Finite B] (S : AlgebraGraphSystem C A B) :
    Finset A := traceReductionList S ∅ Set.finite_univ.toFinset.toList

private lemma traceReduction_const [Finite C] [Finite B] (S : AlgebraGraphSystem C A B) (c : C) :
    subModelTrace S (traceReduction S : Set A) (.const c) = S.trace (.const c) :=
  traceReductionList_spec S ∅ Set.finite_univ.toFinset.toList c
    (Finset.mem_toList.mpr (Set.finite_univ.mem_toFinset.mpr (Set.mem_univ c)))

/-- Invariant & postcondition of Algorithm 4 (`main.tex:7047-7054`): `W_c = Tr(c)` for all `c`,
so `restrictMasterAtoms S (traceReduction S)` preserves term traces. -/
theorem traceReduction_preserves_trace [Finite C] [Finite B] {S : AlgebraGraphSystem C A B}
    (hS : S.IsValid) (t : FreeSemilatSup C) :
    (restrictMasterAtoms S (traceReduction S : Set A)).trace (.term t) = S.trace (.term t) :=
  restrictMasterAtoms_preserves_trace_of_const hS (traceReduction_const S) t

/-- Algorithm 4 preserves all positive and negative trace constraints. -/
theorem traceReduction_preserves_traceConstraints [Finite C] [Finite B]
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (R : RelSet C) :
    (restrictMasterAtoms S (traceReduction S : Set A)).HasTraceConstraints R ↔
      S.HasTraceConstraints R :=
  restrictMasterAtoms_preserves_traceConstraints hS (traceReduction_const S) R

/-- Dual discriminant ${\bf dis}_{M^*}([u], [v]) = {\bf GL}^a([u]) \setminus {\bf GL}^a([v])$
(`main.tex:7065`). -/
def dualDiscriminant (S : AlgebraGraphSystem C A B) (u v : FreeSemilatSup C) : Set B :=
  S.dualGLa (.dual (.term u)) \ S.dualGLa (.dual (.term v))

lemma dualDiscriminant_def (S : AlgebraGraphSystem C A B) (u v : FreeSemilatSup C) :
    dualDiscriminant S u v = S.dualGLa (.dual (.term u)) \ S.dualGLa (.dual (.term v)) := by rfl

private def liftDualAtomSub {Q : Set B} : DualVertex C A {ζ : B // ζ ∈ Q} → DualVertex C A B
  | .dual x => .dual x | .atom ζ => .atom ζ.1

/-- Induced transitively closed dual subgraph system obtained by deleting dual atoms in `B \ Q`
(`main.tex:7069`). -/
def restrictDualAtoms (S : AlgebraGraphSystem C A B) (Q : Set B) :
    AlgebraGraphSystem C A {ζ : B // ζ ∈ Q} where
  masterGraph := S.masterGraph
  dualGraph := { Adj u v := S.dReach (liftDualAtomSub u) (liftDualAtomSub v) }

private lemma restrictDualAtoms_mReach_iff (S : AlgebraGraphSystem C A B) (Q : Set B)
    (x y : MasterVertex C A) : (restrictDualAtoms S Q).mReach x y ↔ S.mReach x y := by
  rw [AlgebraGraphSystem.mReach_def, AlgebraGraphSystem.mReach_def]; rfl

private lemma restrictDualAtoms_dReach_iff (S : AlgebraGraphSystem C A B) (Q : Set B)
    (u v : DualVertex C A {ζ : B // ζ ∈ Q}) : (restrictDualAtoms S Q).dReach u v ↔
      S.dReach (liftDualAtomSub u) (liftDualAtomSub v) := by
  rw [AlgebraGraphSystem.dReach_def]; exact dReach_pullback S liftDualAtomSub

/-- `restrictDualAtoms` preserves `AlgebraGraphSystem.IsValid`. -/
theorem restrictDualAtoms_isValid {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (Q : Set B) :
    (restrictDualAtoms S Q).IsValid where
  const_to_term c t hct := (restrictDualAtoms_mReach_iff S Q _ _).mpr (hS.const_to_term c t hct)
  atom_to_term_iff φ t := by
    simp only [restrictDualAtoms_mReach_iff]; exact hS.atom_to_term_iff φ t
  reverse_edge x y hxy := (restrictDualAtoms_dReach_iff S Q _ _).mpr (hS.reverse_edge x y hxy)

/-- Dual atom deletion preserves all dual positive inclusions `[v] ≤ [u]` (`main.tex:5129`). -/
theorem restrictDualAtoms_preserves_dual_pos (S : AlgebraGraphSystem C A B) (Q : Set B)
    {u v : FreeSemilatSup C} (huv : S.dualGLa (.dual (.term v)) ⊆ S.dualGLa (.dual (.term u))) :
    (restrictDualAtoms S Q).dualGLa (.dual (.term v)) ⊆
      (restrictDualAtoms S Q).dualGLa (.dual (.term u)) := fun ζ hζ ↦ by
  rw [AlgebraGraphSystem.mem_dualGLa, restrictDualAtoms_dReach_iff S Q] at hζ ⊢
  exact AlgebraGraphSystem.mem_dualGLa.mp (huv (AlgebraGraphSystem.mem_dualGLa.mpr hζ))

private noncomputable def dualReductionAux (S : AlgebraGraphSystem C A B) (Q : Finset B) :
    List (OrderRel C) → Finset B
  | [] => Q
  | r :: rest => by
      classical
      exact
        if ∃ ζ, ζ ∈ dualDiscriminant S r.2 r.1 ∩ (Q : Set B) then dualReductionAux S Q rest
        else if hex : ∃ ζ, ζ ∈ dualDiscriminant S r.2 r.1 then
          dualReductionAux S (insert hex.choose Q) rest
        else dualReductionAux S Q rest

private lemma dualReductionAux_mono (S : AlgebraGraphSystem C A B) (Q : Finset B)
    (L : List (OrderRel C)) : Q ⊆ dualReductionAux S Q L := by
  classical
  induction L generalizing Q with
  | nil => exact Finset.Subset.rfl
  | cons _ _ ih =>
    rw [dualReductionAux.eq_2]; split_ifs
    exacts [ih Q, Finset.Subset.trans (Finset.subset_insert _ Q) (ih _), ih Q]

private lemma dualReductionAux_card_le (S : AlgebraGraphSystem C A B) (Q : Finset B)
    (L : List (OrderRel C)) : (dualReductionAux S Q L).card ≤ Q.card + L.length := by
  classical
  induction L generalizing Q with
  | nil => rw [dualReductionAux.eq_1]; simp
  | cons _ _ ih =>
    rw [dualReductionAux.eq_2, List.length_cons]; split_ifs
    · exact Nat.le_trans (ih Q) (Nat.add_le_add_left (Nat.le_succ _) _)
    · have hins := Finset.card_insert_le (Exists.choose ‹_›) Q
      exact Nat.le_trans (ih _) (by omega)
    · exact Nat.le_trans (ih Q) (Nat.add_le_add_left (Nat.le_succ _) _)

private lemma dualReductionAux_hits (S : AlgebraGraphSystem C A B) (Q : Finset B)
    (L : List (OrderRel C)) :
    ∀ r ∈ L, (dualDiscriminant S r.2 r.1).Nonempty →
      ((dualDiscriminant S r.2 r.1) ∩ (dualReductionAux S Q L : Set B)).Nonempty := by
  classical
  induction L generalizing Q with
  | nil => intro _ hr; simp at hr
  | cons _ rest ih =>
    intro r hr hne; rw [List.mem_cons] at hr; rcases hr with rfl | hr
    · rw [dualReductionAux.eq_2]; split_ifs with hhit hex
      · rcases hhit with ⟨ζ, hζd, hζQ⟩; exact ⟨ζ, hζd, dualReductionAux_mono S Q rest hζQ⟩
      · exact ⟨hex.choose, hex.choose_spec,
          dualReductionAux_mono S (insert hex.choose Q) rest (Finset.mem_insert_self _ _)⟩
      · exact absurd hne hex
    · rw [dualReductionAux.eq_2]; split_ifs <;> exact ih _ r hr hne

/-- Algorithm 5 (Appendix C, `main.tex:7061-7071`): greedy dual atom-set reduction selecting at
most one dual atom per negative relation in `Rneg`. -/
noncomputable def dualReduction (S : AlgebraGraphSystem C A B) (Rneg : Finset (OrderRel C)) :
    Finset B := dualReductionAux S ∅ Rneg.toList

/-- Cardinality bound of Algorithm 5 (`main.tex:5129`): `|Q| ≤ |R⁻|`. -/
theorem dualReduction_card_le (S : AlgebraGraphSystem C A B) (Rneg : Finset (OrderRel C)) :
    (dualReduction S Rneg).card ≤ Rneg.card := by
  simpa [dualReduction] using dualReductionAux_card_le S ∅ Rneg.toList

/-- The reduced dual atom set `dualReduction S Rneg` hits every nonempty dual discriminant
`dis_{M*}([r.2], [r.1])` for `r ∈ Rneg`. -/
theorem dualReduction_hits_nonempty (S : AlgebraGraphSystem C A B) (Rneg : Finset (OrderRel C))
    {r : OrderRel C} (hr : r ∈ Rneg) (hne : (dualDiscriminant S r.2 r.1).Nonempty) :
    ((dualDiscriminant S r.2 r.1) ∩ (dualReduction S Rneg : Set B)).Nonempty :=
  dualReductionAux_hits S ∅ Rneg.toList r (Finset.mem_toList.mpr hr) hne

/-- Algorithm 5 preserves negative relations `r ∈ Rneg`. -/
theorem dualReduction_preserves_neg (S : AlgebraGraphSystem C A B) (Rneg : Finset (OrderRel C))
    {r : OrderRel C} (hr : r ∈ Rneg) (hne : (dualDiscriminant S r.2 r.1).Nonempty) :
    (dualDiscriminant (restrictDualAtoms S (dualReduction S Rneg : Set B)) r.2 r.1).Nonempty := by
  rcases dualReduction_hits_nonempty S Rneg hr hne with ⟨ζ, hζd, hζQ⟩
  rw [dualDiscriminant_def] at hζd ⊢
  refine ⟨⟨ζ, hζQ⟩, ?_, ?_⟩ <;>
    rw [AlgebraGraphSystem.mem_dualGLa, restrictDualAtoms_dReach_iff]
  · exact AlgebraGraphSystem.mem_dualGLa.mp hζd.1
  · exact fun h ↦ hζd.2 (AlgebraGraphSystem.mem_dualGLa.mpr h)

/-- Algorithm 5 preserves dual positive relations `R.pos`. -/
theorem dualReduction_preserves_dual_pos (S : AlgebraGraphSystem C A B)
    (Rneg : Finset (OrderRel C)) {u v : FreeSemilatSup C}
    (huv : S.dualGLa (.dual (.term v)) ⊆ S.dualGLa (.dual (.term u))) :
    (restrictDualAtoms S (dualReduction S Rneg : Set B)).dualGLa (.dual (.term v)) ⊆
      (restrictDualAtoms S (dualReduction S Rneg : Set B)).dualGLa (.dual (.term u)) :=
  restrictDualAtoms_preserves_dual_pos S _ huv

end Reductions

/-! ### 5. Theorem 5 (Appendix B, `main.tex:6855-6863`) -/

section Redundancy

variable {C : Type u} {A : Type v}

/-- Atomized model obtained by eliminating atom `φ` from `M` (`main.tex:6859`). -/
def AtomizedModel.removeAtom (M : AtomizedModel C A) (φ : A) : AtomizedModel C A where
  constAtoms c := M.constAtoms c \ {φ}

@[simp, grind =]
lemma AtomizedModel.removeAtom_constAtoms (M : AtomizedModel C A) (φ : A) (c : C) :
    (M.removeAtom φ).constAtoms c = M.constAtoms c \ {φ} := by
  unfold AtomizedModel.removeAtom; rfl

@[simp, grind =]
lemma AtomizedModel.removeAtom_termAtoms (M : AtomizedModel C A) (φ : A)
    (t : FreeSemilatSup C) : (M.removeAtom φ).termAtoms t = M.termAtoms t \ {φ} := by
  ext ψ; simp only [AtomizedModel.mem_termAtoms, Set.mem_sdiff, Set.mem_singleton_iff,
    AtomizedModel.removeAtom_constAtoms]
  exact ⟨fun ⟨c, hc, hψ, hne⟩ ↦ ⟨⟨c, hc, hψ⟩, hne⟩, fun ⟨⟨c, hc, hψ⟩, hne⟩ ↦ ⟨c, hc, hψ, hne⟩⟩

/-- Literal redundancy predicate from `main.tex:6856`, omitting `η ≠ φ` (see
`literallyRedundant_elim_counterexample`). -/
def AtomizedModel.IsLiterallyRedundant (M : AtomizedModel C A) (φ : A) : Prop :=
  ∀ c : C, φ ∈ M.constAtoms c → ∃ η : A, η ∈ M.constAtoms c ∧ M.AtomLarger φ η

lemma AtomizedModel.isLiterallyRedundant_def (M : AtomizedModel C A) (φ : A) :
    M.IsLiterallyRedundant φ = (∀ c : C, φ ∈ M.constAtoms c →
      ∃ η : A, η ∈ M.constAtoms c ∧ M.AtomLarger φ η) := by
  unfold AtomizedModel.IsLiterallyRedundant; rfl

/-- Repaired redundancy predicate matching the proof of Theorem 5 (`main.tex:6863`, `"some other
atom η_c < c"`), requiring a distinct atom `η ≠ φ`. -/
def AtomizedModel.IsProperlyRedundant (M : AtomizedModel C A) (φ : A) : Prop :=
  ∀ c : C, φ ∈ M.constAtoms c → ∃ η : A, η ≠ φ ∧ η ∈ M.constAtoms c ∧ M.AtomLarger φ η

lemma AtomizedModel.isProperlyRedundant_def (M : AtomizedModel C A) (φ : A) :
    M.IsProperlyRedundant φ = (∀ c : C, φ ∈ M.constAtoms c →
      ∃ η : A, η ≠ φ ∧ η ∈ M.constAtoms c ∧ M.AtomLarger φ η) := by
  unfold AtomizedModel.IsProperlyRedundant; rfl

/-- Counterexample to the literal wording of Theorem 5 (Appendix B, `main.tex:6856`): omitting
`η ≠ φ` makes the sole atom `()` in a 2-constant non-degenerate model satisfy
`IsLiterallyRedundant`, even though eliminating `()` alters `modelLe`. -/
theorem literallyRedundant_elim_counterexample :
    ∃ (M : AtomizedModel Bool Unit) (φ : Unit),
      M.constAtoms true ≠ M.constAtoms false ∧
      M.IsLiterallyRedundant φ ∧
      ¬ M.modelLe (FreeSemilatSup.singleton true) (FreeSemilatSup.singleton false) ∧
      (M.removeAtom φ).modelLe
        (FreeSemilatSup.singleton true) (FreeSemilatSup.singleton false) := by
  let M : AtomizedModel Bool Unit := ⟨fun b ↦ if b then {()} else ∅⟩
  refine ⟨M, (), ?_, ?_, ?_, ?_⟩
  · intro heq; have hm : () ∈ M.constAtoms false := by rw [← heq]; simp [M]
    simp [M] at hm
  · rw [AtomizedModel.isLiterallyRedundant_def]
    exact fun _ hφ ↦ ⟨(), hφ, (AtomizedModel.atomLarger_iff M).mpr fun _ h ↦ h⟩
  · intro hle; rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton,
      AtomizedModel.termAtoms_singleton] at hle
    have hm : () ∈ M.constAtoms false := hle (by simp [M]); simp [M] at hm
  · rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton,
      AtomizedModel.termAtoms_singleton, AtomizedModel.removeAtom_constAtoms,
      AtomizedModel.removeAtom_constAtoms]; intro ψ hψ; simp [M] at hψ

private lemma properlyRedundant_of_pinning [Finite C] (M : AtomizedModel C A) (φ : A) (c : C)
    (hφc : φ ∈ M.constAtoms c)
    (himp : (M.removeAtom φ).modelLe (FreeSemilatSup.singleton c) (pinningTerm M φ) →
      M.modelLe (FreeSemilatSup.singleton c) (pinningTerm M φ)) :
    ∃ η : A, η ≠ φ ∧ η ∈ M.constAtoms c ∧ M.AtomLarger φ η := by
  have hnot : ¬ (M.removeAtom φ).modelLe (FreeSemilatSup.singleton c) (pinningTerm M φ) := by
    intro h
    refine not_mem_termAtoms_pinningTerm M φ ((AtomizedModel.modelLe_iff _).mp (himp h) ?_)
    rwa [AtomizedModel.termAtoms_singleton]
  rw [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton,
    AtomizedModel.removeAtom_constAtoms, AtomizedModel.removeAtom_termAtoms] at hnot
  simp only [Set.not_subset, Set.mem_sdiff, Set.mem_singleton_iff] at hnot
  rcases hnot with ⟨η, ⟨hηc, hne⟩, hnot_pin⟩
  refine ⟨η, hne, hηc, (AtomizedModel.atomLarger_iff M).mpr fun d hηd ↦ by_contra fun hφd ↦ ?_⟩
  exact hnot_pin ⟨(AtomizedModel.mem_termAtoms M).mpr ⟨d, mem_pinningTerm_iff.mpr hφd, hηd⟩, hne⟩

/-- **Theorem 5** (Appendix B, `main.tex:6855-6863`, `label: redundantAtom`): in a
finite-constant atomized model `M`, an atom `φ` can be eliminated without altering `M.modelLe` if
and only if `M.IsProperlyRedundant φ`. -/
theorem redundantAtom_iff [Finite C] (M : AtomizedModel C A) (φ : A) :
    M.IsProperlyRedundant φ ↔
      ∀ a b : FreeSemilatSup C, (M.removeAtom φ).modelLe a b ↔ M.modelLe a b := by
  rw [AtomizedModel.isProperlyRedundant_def]; constructor
  · intro hred a b; constructor
    · intro hrem; rw [AtomizedModel.modelLe_iff, AtomizedModel.removeAtom_termAtoms,
        AtomizedModel.removeAtom_termAtoms] at hrem
      rw [AtomizedModel.modelLe_iff]; intro ψ hψa; by_cases hψ : ψ = φ
      · subst hψ; rcases (AtomizedModel.mem_termAtoms M).mp hψa with ⟨c, hca, hφc⟩
        rcases hred c hφc with ⟨η, hne, hηc, hlarger⟩
        rcases (AtomizedModel.mem_termAtoms M).mp
          (hrem ⟨(AtomizedModel.mem_termAtoms M).mpr ⟨c, hca, hηc⟩, hne⟩).1 with ⟨e, heb, hηe⟩
        exact (AtomizedModel.mem_termAtoms M).mpr
          ⟨e, heb, (AtomizedModel.atomLarger_iff M).mp hlarger e hηe⟩
      · exact (hrem ⟨hψa, hψ⟩).1
    · intro hle; rw [AtomizedModel.modelLe_iff] at hle
      rw [AtomizedModel.modelLe_iff, AtomizedModel.removeAtom_termAtoms,
        AtomizedModel.removeAtom_termAtoms]; exact fun ψ hψ ↦ ⟨hle hψ.1, hψ.2⟩
  · exact fun heq c hφc ↦ properlyRedundant_of_pinning M φ c hφc (heq _ _).mp

/-- Nonempty-term variant of Theorem 5 (`main.tex:6855-6863`, `label: redundantAtom`): when at
least one constant `d` omits `φ`, preserving `modelLe` on nonempty terms suffices for
`M.IsProperlyRedundant φ`. -/
theorem redundantAtom_nonempty_iff [Finite C] (M : AtomizedModel C A) (φ : A)
    (hd : ∃ d : C, φ ∉ M.constAtoms d) :
    M.IsProperlyRedundant φ ↔
      ∀ a b : FreeSemilatSup C, a ≠ ⊥ → b ≠ ⊥ →
        ((M.removeAtom φ).modelLe a b ↔ M.modelLe a b) := by
  refine ⟨fun hred a b _ _ ↦ (redundantAtom_iff M φ).mp hred a b, fun heq ↦ ?_⟩
  rw [AtomizedModel.isProperlyRedundant_def]; intro c hφc; rcases hd with ⟨d, hφd⟩
  have hpin_ne : pinningTerm M φ ≠ ⊥ := fun hbot ↦
    FreeSemilatSup.not_mem_bot d (hbot ▸ mem_pinningTerm_iff.mpr hφd)
  exact properlyRedundant_of_pinning M φ c hφc
    (heq _ _ (FreeSemilatSup.singleton_ne_bot c) hpin_ne).mp

end Redundancy

end Papers.arxiv_1803_05252
