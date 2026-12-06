module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v4,
   https://arxiv.org/abs/1808.02943v4, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02943.ProofTrees
public import Mathlib.Data.Seq.Basic

/-!
# Basic Examples of Inference Systems with Coaxioms

This module formalizes the introductory sequence/list examples and directed-graph reachability
examples from Sections 1, 2.1–2.2, and 5 of Francesco Dagnino's paper *Coaxioms: flexible
coinductive definitions by inference systems* (`arXiv:1808.02943v4`, DOI
`10.23638/LMCS-15(1:26)2019`), under standard Lean axioms. Context-free grammar `first` sets are
formalized in `Papers.arxiv_1808_02943.ExamplesCFG`.

## Main declarations

- **Infinite sequences**: `constSeq`, `constOneSeq`.
- **List predicates**: `memberPredRules`, `allPosPredRules`, `memberRules`/`memberCoaxioms`,
  `allPosRules`/`allPosCoaxioms`/`allPosSpec`, `maxElemRules`/`maxElemCoaxioms`,
  `elemsRules`/`elemsCoaxioms`, with inductive/coinductive counterexamples on `constOneSeq` and
  exact characterizations (`mem_gen_*_iff`). Section 5 reasoning principles are shown via
  `allPos_completeness` (`InferenceSystem.bounded_coinduction`) and `allPos_soundness`
  (`IsApproxProofTree` / `mem_iterate_op_ind_extendWith_iff_exists_approxProofTree`).
- **Graph reachability**: `Digraph.reachableSet`, `visitRules`, `visitCoaxioms`,
  `mem_gen_visitRules_iff`, and the 3-node example (`ConcreteNode`, `concreteGraph`,
  `concreteVisitRules`, `concreteVisitCoaxioms`, iterations
  `concreteVisit_extendWith_iterate_{one,two,three}`, `concreteVisit_restrictTo_iterate_{one,two}`,
  and `concreteVisit_gen_eq`).

## Source correspondence

- `intro.tex` (`arXiv:1808.02943v4`, §1): `memberPred` (`33-43`), `allPosPred` (`45-57`),
  `member` (`59-71`), `allPos` (`73-83`), `maxElem` (`84-95`).
- `coaxioms.tex` (`arXiv:1808.02943v4`, §2.1): general `visit` (`25-37`), concrete 3-node graph
  of Figure 1 (`38-62`), `maxElem`/`elems`/`member`/`allPos` (`234-314`).
- `sem-coaxioms.tex` (`arXiv:1808.02943v4`, §2.2): concrete 3-node iterative computation (`38-68`).
- `reasoning.tex` (`arXiv:1808.02943v4`, §5): `allPos` completeness and soundness (`25-72`).

## Formalization notes

- `mem_gen_elemsRules_iff` and `mem_gen_visitRules_iff` include the exact `S.Finite` domain
  characterization required because well-founded derivations in `Ind(I ∪ γ)` build only finite
  sets; see `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1808_02943

open Function Set

/-! ### Constant infinite sequence helpers -/

section ConstSeq

/-- The infinite sequence constantly equal to `a`. -/
def constSeq {α : Type*} (a : α) : Stream'.Seq α := Stream'.Seq.ofStream (Stream'.const a)

/-- Unfolding lemma for `constSeq`. -/
theorem constSeq_def {α : Type*} (a : α) :
    constSeq a = Stream'.Seq.ofStream (Stream'.const a) := by rfl

/-- Every index of `constSeq a` holds `some a`. -/
@[simp, grind =] lemma get?_constSeq {α : Type*} (a : α) (n : ℕ) :
    (constSeq a).get? n = some a := by rfl

/-- `constSeq a` satisfies `constSeq a = Stream'.Seq.cons a (constSeq a)`. -/
theorem constSeq_eq_cons {α : Type*} (a : α) : constSeq a = Stream'.Seq.cons a (constSeq a) := by
  ext n; cases n <;> simp

/-- `constSeq a` does not terminate. -/
@[simp] theorem not_terminates_constSeq {α : Type*} (a : α) : ¬ (constSeq a).Terminates := by
  rintro ⟨n, hn⟩; change (constSeq a).get? n = none at hn; rw [get?_constSeq] at hn; contradiction

/-- Membership in `constSeq a` characterizes equality with `a`. -/
@[simp, grind =] theorem mem_constSeq_iff {α : Type*} {a x : α} : x ∈ constSeq a ↔ x = a := by
  rw [Stream'.Seq.mem_iff_exists_get?]; simp [eq_comm]

/-- The infinite sequence of `1`s over `ℤ`. -/
def constOneSeq : Stream'.Seq ℤ := constSeq (1 : ℤ)

/-- Unfolding lemma for `constOneSeq`. -/
theorem constOneSeq_def : constOneSeq = constSeq (1 : ℤ) := by rfl

/-- `constOneSeq` satisfies `constOneSeq = Stream'.Seq.cons 1 constOneSeq`. -/
theorem constOneSeq_eq_cons : constOneSeq = Stream'.Seq.cons 1 constOneSeq :=
  constSeq_eq_cons (1 : ℤ)

/-- `constOneSeq` does not terminate. -/
@[simp] theorem not_terminates_constOneSeq : ¬ constOneSeq.Terminates :=
  not_terminates_constSeq (1 : ℤ)

/-- An integer belongs to `constOneSeq` iff it equals `1`. -/
@[simp, grind =] theorem mem_constOneSeq_iff {x : ℤ} : x ∈ constOneSeq ↔ x = 1 := mem_constSeq_iff

end ConstSeq

/-! ### List membership predicate `memberPred` -/

section MemberPred

/-- Inference rules for `memberPred(x, l)` on `ℤ × Stream'.Seq ℤ`. -/
def memberPredRules : InferenceSystem (ℤ × Stream'.Seq ℤ) :=
  {r | (∃ x l, r = InferenceRule.axiom (x, Stream'.Seq.cons x l)) ∨
       (∃ x y l, x ≠ y ∧ r = ⟨{(x, l)}, (x, Stream'.Seq.cons y l)⟩)}

/-- Unfolding lemma for `memberPredRules`. -/
theorem memberPredRules_def : memberPredRules =
    {r | (∃ x l, r = InferenceRule.axiom (x, Stream'.Seq.cons x l)) ∨
         (∃ x y l, x ≠ y ∧ r = ⟨{(x, l)}, (x, Stream'.Seq.cons y l)⟩)} := by rfl

/-- Characterization of rule membership in `memberPredRules`. -/
@[simp, grind =] lemma mem_memberPredRules_iff {r : InferenceRule (ℤ × Stream'.Seq ℤ)} :
    r ∈ memberPredRules ↔ (∃ x l, r = InferenceRule.axiom (x, Stream'.Seq.cons x l)) ∨
      (∃ x y l, x ≠ y ∧ r = ⟨{(x, l)}, (x, Stream'.Seq.cons y l)⟩) := Iff.rfl

/-- The inductive interpretation of `memberPredRules` coincides with `Stream'.Seq` membership. -/
theorem mem_ind_memberPredRules_iff (x : ℤ) (l : Stream'.Seq ℤ) :
    (x, l) ∈ memberPredRules.ind ↔ x ∈ l := by
  constructor
  · intro h
    have hc : memberPredRules.IsClosed {p : ℤ × Stream'.Seq ℤ | p.1 ∈ p.2} := by
      rw [InferenceSystem.isClosed_iff_forall]
      rintro r (⟨x', l', rfl⟩ | ⟨_, y', _, _, rfl⟩) hprem
      · exact Stream'.Seq.mem_cons x' l'
      · exact Stream'.Seq.mem_cons_of_mem y' (hprem rfl)
    exact InferenceSystem.ind_principle hc h
  · intro hx; refine Stream'.Seq.mem_rec_on hx (C := fun s ↦ (x, s) ∈ memberPredRules.ind) ?_
    intro y s hstep; by_cases hxy : x = y
    · subst hxy; exact InferenceSystem.isClosed_ind _
        ⟨InferenceRule.axiom (x, Stream'.Seq.cons x s), Or.inl ⟨x, s, rfl⟩, Set.empty_subset _, rfl⟩
    · exact InferenceSystem.isClosed_ind _ ⟨⟨{(x, s)}, (x, Stream'.Seq.cons y s)⟩,
        Or.inr ⟨x, y, s, hxy, rfl⟩, Set.singleton_subset_iff.mpr (hstep.resolve_left hxy), rfl⟩

end MemberPred

/-! ### All-positive predicate `allPosPred` -/

section AllPosPred

/-- Inference rules for `allPosPred(l)` on `Stream'.Seq ℤ`. -/
def allPosPredRules : InferenceSystem (Stream'.Seq ℤ) :=
  {r | r = InferenceRule.axiom Stream'.Seq.nil ∨
       (∃ (x : ℤ) (l : Stream'.Seq ℤ), 0 < x ∧ r = ⟨{l}, Stream'.Seq.cons x l⟩)}

/-- Unfolding lemma for `allPosPredRules`. -/
theorem allPosPredRules_def : allPosPredRules =
    {r | r = InferenceRule.axiom Stream'.Seq.nil ∨
         (∃ (x : ℤ) (l : Stream'.Seq ℤ), 0 < x ∧ r = ⟨{l}, Stream'.Seq.cons x l⟩)} := by rfl

/-- Characterization of rule membership in `allPosPredRules`. -/
@[simp, grind =] lemma mem_allPosPredRules_iff {r : InferenceRule (Stream'.Seq ℤ)} :
    r ∈ allPosPredRules ↔ r = InferenceRule.axiom Stream'.Seq.nil ∨
      (∃ (x : ℤ) (l : Stream'.Seq ℤ), 0 < x ∧ r = ⟨{l}, Stream'.Seq.cons x l⟩) := Iff.rfl

/-- Every sequence in `allPosPredRules.ind` terminates and has strictly positive entries. -/
theorem terminates_of_mem_ind_allPosPredRules {l : Stream'.Seq ℤ} (hl : l ∈ allPosPredRules.ind) :
    l.Terminates ∧ ∀ x ∈ l, 0 < x := by
  have hc : allPosPredRules.IsClosed {s : Stream'.Seq ℤ | s.Terminates ∧ ∀ x ∈ s, 0 < x} := by
    rw [InferenceSystem.isClosed_iff_forall]; rintro r (rfl | ⟨x, s, hx, rfl⟩) hprem
    · exact ⟨Stream'.Seq.terminates_nil, fun _ hm ↦ (Stream'.Seq.notMem_nil _ hm).elim⟩
    · obtain ⟨ht, ha⟩ := hprem rfl; refine ⟨Stream'.Seq.terminates_cons_iff.mpr ht, fun y hy ↦ ?_⟩
      rcases Stream'.Seq.mem_cons_iff.mp hy with rfl | hy <;> [exact hx; exact ha y hy]
  exact InferenceSystem.ind_principle hc hl

/-- `constOneSeq` does not belong to `allPosPredRules.ind`. -/
theorem constOneSeq_notMem_ind_allPosPredRules : constOneSeq ∉ allPosPredRules.ind :=
  fun h ↦ not_terminates_constOneSeq (terminates_of_mem_ind_allPosPredRules h).1

/-- The coinductive interpretation of `allPosPredRules` characterizes all-positive sequences. -/
theorem mem_coind_allPosPredRules_iff (l : Stream'.Seq ℤ) :
    l ∈ allPosPredRules.coind ↔ ∀ x ∈ l, 0 < x := by
  constructor
  · intro hl; refine Stream'.Seq.all_coind (fun s ↦ s ∈ allPosPredRules.coind) hl ?_
    intro _ _ hcons
    obtain ⟨r, rfl | ⟨_, _, hx, rfl⟩, hprem, hconc⟩ :=
      InferenceSystem.isConsistent_coind allPosPredRules hcons
    · exact absurd hconc.symm Stream'.Seq.cons_ne_nil
    · obtain ⟨rfl, rfl⟩ := Stream'.Seq.cons_eq_cons.mp hconc; exact ⟨hx, hprem rfl⟩
  · intro hall
    have hcons : allPosPredRules.IsConsistent {s | ∀ x ∈ s, 0 < x} := by
      intro s hs; cases s with
      | nil => exact ⟨InferenceRule.axiom Stream'.Seq.nil, Or.inl rfl, Set.empty_subset _, rfl⟩
      | cons x s' => exact ⟨⟨{s'}, Stream'.Seq.cons x s'⟩,
          Or.inr ⟨x, s', hs x (Stream'.Seq.mem_cons x s'), rfl⟩,
          Set.singleton_subset_iff.mpr fun y hy ↦ hs y (Stream'.Seq.mem_cons_of_mem x hy), rfl⟩
    exact InferenceSystem.coind_principle hcons hall

/-- `constOneSeq` belongs to `allPosPredRules.coind`. -/
theorem constOneSeq_mem_coind_allPosPredRules : constOneSeq ∈ allPosPredRules.coind :=
  (mem_coind_allPosPredRules_iff constOneSeq).mpr fun _ hx ↦ by
    rw [mem_constOneSeq_iff.mp hx]; omega

end AllPosPred

/-! ### Boolean list membership `member` -/

section Member

/-- Inference rules for the boolean list membership judgement `member(x, l, b)`. -/
def memberRules : InferenceSystem (ℤ × Stream'.Seq ℤ × Bool) :=
  {r | (∃ x : ℤ, r = InferenceRule.axiom (x, Stream'.Seq.nil, false)) ∨
       (∃ (x : ℤ) (l : Stream'.Seq ℤ), r = InferenceRule.axiom (x, Stream'.Seq.cons x l, true)) ∨
       (∃ (x y : ℤ) (l : Stream'.Seq ℤ) (b : Bool),
          x ≠ y ∧ r = ⟨{(x, l, b)}, (x, Stream'.Seq.cons y l, b)⟩)}

/-- Unfolding lemma for `memberRules`. -/
theorem memberRules_def : memberRules =
    {r | (∃ x : ℤ, r = InferenceRule.axiom (x, Stream'.Seq.nil, false)) ∨
         (∃ (x : ℤ) (l : Stream'.Seq ℤ),
            r = InferenceRule.axiom (x, Stream'.Seq.cons x l, true)) ∨
         (∃ (x y : ℤ) (l : Stream'.Seq ℤ) (b : Bool),
            x ≠ y ∧ r = ⟨{(x, l, b)}, (x, Stream'.Seq.cons y l, b)⟩)} := by rfl

/-- Characterization of rule membership in `memberRules`. -/
@[simp, grind =] lemma mem_memberRules_iff {r : InferenceRule (ℤ × Stream'.Seq ℤ × Bool)} :
    r ∈ memberRules ↔ (∃ x : ℤ, r = InferenceRule.axiom (x, Stream'.Seq.nil, false)) ∨
      (∃ (x : ℤ) (l : Stream'.Seq ℤ), r = InferenceRule.axiom (x, Stream'.Seq.cons x l, true)) ∨
      (∃ (x y : ℤ) (l : Stream'.Seq ℤ) (b : Bool),
         x ≠ y ∧ r = ⟨{(x, l, b)}, (x, Stream'.Seq.cons y l, b)⟩) := Iff.rfl

/-- Coaxioms for `memberRules`: `(x, l, false)` for all `x` and `l`. -/
def memberCoaxioms : Set (ℤ × Stream'.Seq ℤ × Bool) := {p | p.2.2 = false}

/-- Unfolding lemma for `memberCoaxioms`. -/
theorem memberCoaxioms_def : memberCoaxioms = {p | p.2.2 = false} := by rfl

/-- Membership in `memberCoaxioms`. -/
@[simp, grind =] lemma mem_memberCoaxioms_iff {x : ℤ} {l : Stream'.Seq ℤ} {b : Bool} :
    (x, l, b) ∈ memberCoaxioms ↔ b = false := Iff.rfl

/-- Intended specification for `member(x, l, b)`: `b = true ↔ x ∈ l`. -/
def memberSpec : Set (ℤ × Stream'.Seq ℤ × Bool) := {p | p.2.2 = true ↔ p.1 ∈ p.2.1}

/-- Unfolding lemma for `memberSpec`. -/
theorem memberSpec_def : memberSpec = {p | p.2.2 = true ↔ p.1 ∈ p.2.1} := by rfl

/-- Membership in `memberSpec`. -/
@[simp, grind =] lemma mem_memberSpec_iff {x : ℤ} {l : Stream'.Seq ℤ} {b : Bool} :
    (x, l, b) ∈ memberSpec ↔ (b = true ↔ x ∈ l) := Iff.rfl

/-- `(2, constOneSeq, false)` is not inductively derivable in `memberRules`. -/
theorem two_constOneSeq_false_notMem_ind_memberRules :
    ((2 : ℤ), constOneSeq, false) ∉ memberRules.ind := by
  intro h
  have hc : memberRules.IsClosed
      {p : ℤ × Stream'.Seq ℤ × Bool | p.2.2 = false → p.2.1.Terminates} := by
    rw [InferenceSystem.isClosed_iff_forall]
    rintro r (⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩) hprem
    · exact fun _ ↦ Stream'.Seq.terminates_nil
    · exact fun hf ↦ False.elim (by cases hf)
    · exact fun hf ↦ Stream'.Seq.terminates_cons_iff.mpr (hprem rfl hf)
  exact not_terminates_constOneSeq (InferenceSystem.ind_principle hc h rfl)

/-- Both `(2, constOneSeq, true)` and `(2, constOneSeq, false)` belong to `memberRules.coind`. -/
theorem two_constOneSeq_mem_coind_memberRules (b : Bool) :
    ((2 : ℤ), constOneSeq, b) ∈ memberRules.coind := by
  have hc : memberRules.IsConsistent {((2 : ℤ), constOneSeq, b)} := by
    rintro p rfl; exact ⟨⟨{((2 : ℤ), constOneSeq, b)}, (2, Stream'.Seq.cons 1 constOneSeq, b)⟩,
      Or.inr (Or.inr ⟨2, 1, constOneSeq, b, by omega, rfl⟩), Set.Subset.rfl,
      congrArg (fun s ↦ ((2 : ℤ), s, b)) constOneSeq_eq_cons.symm⟩
  exact InferenceSystem.coind_principle hc rfl

/-- Completeness of `(memberRules, memberCoaxioms)` via bounded coinduction. -/
theorem member_completeness : memberSpec ⊆ memberRules.gen memberCoaxioms := by
  have hcons : memberRules.IsConsistent memberSpec := by
    rintro ⟨x, l, b⟩ hspec; rw [mem_memberSpec_iff] at hspec; cases l with
    | nil =>
      have hbf : b = false := by cases b <;> [rfl; exact absurd (hspec.mp rfl) (by simp)]
      subst hbf; exact ⟨InferenceRule.axiom (x, Stream'.Seq.nil, false), Or.inl ⟨x, rfl⟩,
        Set.empty_subset _, rfl⟩
    | cons y l' =>
      by_cases hxy : x = y
      · subst hxy; have hbt : b = true := hspec.mpr (Stream'.Seq.mem_cons x l'); subst hbt
        exact ⟨InferenceRule.axiom (x, Stream'.Seq.cons x l', true), Or.inr (Or.inl ⟨x, l', rfl⟩),
          Set.empty_subset _, rfl⟩
      · have hprem : (x, l', b) ∈ memberSpec := by
          rw [mem_memberSpec_iff]; simpa [Stream'.Seq.mem_cons_iff, hxy] using hspec
        exact ⟨⟨{(x, l', b)}, (x, Stream'.Seq.cons y l', b)⟩,
          Or.inr (Or.inr ⟨x, y, l', b, hxy, rfl⟩), Set.singleton_subset_iff.mpr hprem, rfl⟩
  have hsub : memberSpec ⊆ (memberRules.extendWith memberCoaxioms).ind := by
    rintro ⟨x, l, b⟩ hspec; rw [mem_memberSpec_iff] at hspec; cases b
    · exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (x, l, false),
        InferenceSystem.axiom_mem_extendWith (mem_memberCoaxioms_iff.mpr rfl),
        Set.empty_subset _, rfl⟩
    · refine Stream'.Seq.mem_rec_on (hspec.mp rfl)
        (C := fun s ↦ (x, s, true) ∈ (memberRules.extendWith memberCoaxioms).ind) ?_
      intro y s hstep; by_cases hxy : x = y
      · subst hxy; exact InferenceSystem.isClosed_ind _
          ⟨InferenceRule.axiom (x, Stream'.Seq.cons x s, true),
            InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inl ⟨x, s, rfl⟩)),
            Set.empty_subset _, rfl⟩
      · exact InferenceSystem.isClosed_ind _
          ⟨⟨{(x, s, true)}, (x, Stream'.Seq.cons y s, true)⟩,
            InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inr ⟨x, y, s, true, hxy, rfl⟩)),
            Set.singleton_subset_iff.mpr (hstep.resolve_left hxy), rfl⟩
  exact InferenceSystem.bounded_coinduction hcons hsub

/-- Soundness of `(memberRules, memberCoaxioms)` with respect to `memberSpec`. -/
theorem member_soundness : memberRules.gen memberCoaxioms ⊆ memberSpec := by
  rintro ⟨x, l, b⟩ hgen; rw [mem_memberSpec_iff]; constructor
  · rintro rfl
    have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
    have hclosed : (memberRules.extendWith memberCoaxioms).IsClosed
        {p : ℤ × Stream'.Seq ℤ × Bool | p.2.2 = true → p.1 ∈ p.2.1} := by
      rw [InferenceSystem.isClosed_iff_forall]
      rintro r ((⟨x', rfl⟩ | ⟨x', l', rfl⟩ | ⟨x', y', l', _, _, rfl⟩) | ⟨c, hc, rfl⟩) hprem
      · simp
      · exact fun _ ↦ Stream'.Seq.mem_cons x' l'
      · exact fun hb ↦ Stream'.Seq.mem_cons_of_mem y' (hprem rfl hb)
      · exact fun hb ↦ False.elim (by cases hc.symm.trans hb)
    exact InferenceSystem.ind_principle hclosed hind rfl
  · intro hx; cases b
    · exfalso; refine Stream'.Seq.mem_rec_on hx
        (C := fun s ↦ (x, s, false) ∉ memberRules.gen memberCoaxioms) ?_ hgen
      intro y s hstep hmem
      obtain ⟨r, ⟨x', rfl⟩ | ⟨x', l', rfl⟩ | ⟨x', y', l', b', hne, rfl⟩, hprem, hconc⟩ :=
        InferenceSystem.isConsistent_gen memberRules memberCoaxioms hmem
      · exact absurd (congrArg (fun p ↦ p.2.1) hconc).symm Stream'.Seq.cons_ne_nil
      · exact Bool.noConfusion (congrArg (fun p ↦ p.2.2) hconc)
      · have hx' : x' = x := congrArg Prod.fst hconc
        have hl' : Stream'.Seq.cons y' l' = Stream'.Seq.cons y s := congrArg (fun p ↦ p.2.1) hconc
        have hb' : b' = false := congrArg (fun p ↦ p.2.2) hconc
        obtain ⟨rfl, rfl⟩ := Stream'.Seq.cons_eq_cons.mp hl'
        exact (hstep.resolve_left (hx' ▸ hne)) (hx' ▸ hb' ▸ hprem rfl)
    · rfl

/-- Exact characterization of `memberRules.gen memberCoaxioms`. -/
theorem mem_gen_memberRules_iff (x : ℤ) (l : Stream'.Seq ℤ) (b : Bool) :
    (x, l, b) ∈ memberRules.gen memberCoaxioms ↔ (b = true ↔ x ∈ l) :=
  ⟨fun h ↦ member_soundness h, fun h ↦ member_completeness h⟩

end Member

/-! ### Boolean `allPos` and Section 5 reasoning principles -/

section AllPos

/-- Inference rules for the boolean judgement `allPos(l, b)` on `Stream'.Seq ℤ × Bool`. -/
def allPosRules : InferenceSystem (Stream'.Seq ℤ × Bool) :=
  {r | r = InferenceRule.axiom (Stream'.Seq.nil, true) ∨
       (∃ (x : ℤ) (l : Stream'.Seq ℤ),
          x ≤ 0 ∧ r = InferenceRule.axiom (Stream'.Seq.cons x l, false)) ∨
       (∃ (x : ℤ) (l : Stream'.Seq ℤ) (b : Bool),
          0 < x ∧ r = ⟨{(l, b)}, (Stream'.Seq.cons x l, b)⟩)}

/-- Unfolding lemma for `allPosRules`. -/
theorem allPosRules_def : allPosRules =
    {r | r = InferenceRule.axiom (Stream'.Seq.nil, true) ∨
         (∃ (x : ℤ) (l : Stream'.Seq ℤ),
            x ≤ 0 ∧ r = InferenceRule.axiom (Stream'.Seq.cons x l, false)) ∨
         (∃ (x : ℤ) (l : Stream'.Seq ℤ) (b : Bool),
            0 < x ∧ r = ⟨{(l, b)}, (Stream'.Seq.cons x l, b)⟩)} := by rfl

/-- Characterization of rule membership in `allPosRules`. -/
@[simp, grind =] lemma mem_allPosRules_iff {r : InferenceRule (Stream'.Seq ℤ × Bool)} :
    r ∈ allPosRules ↔ r = InferenceRule.axiom (Stream'.Seq.nil, true) ∨
      (∃ (x : ℤ) (l : Stream'.Seq ℤ),
         x ≤ 0 ∧ r = InferenceRule.axiom (Stream'.Seq.cons x l, false)) ∨
      (∃ (x : ℤ) (l : Stream'.Seq ℤ) (b : Bool),
         0 < x ∧ r = ⟨{(l, b)}, (Stream'.Seq.cons x l, b)⟩) := Iff.rfl

/-- Coaxioms for `allPosRules`: `(l, true)` for every list `l`. -/
def allPosCoaxioms : Set (Stream'.Seq ℤ × Bool) := {p | p.2 = true}

/-- Unfolding lemma for `allPosCoaxioms`. -/
theorem allPosCoaxioms_def : allPosCoaxioms = {p | p.2 = true} := by rfl

/-- Membership in `allPosCoaxioms`. -/
@[simp, grind =] lemma mem_allPosCoaxioms_iff {l : Stream'.Seq ℤ} {b : Bool} :
    (l, b) ∈ allPosCoaxioms ↔ b = true := Iff.rfl

/-- Intended specification `Spec^{allPos}`: `b = true ↔ ∀ x ∈ l, 0 < x`. -/
def allPosSpec : Set (Stream'.Seq ℤ × Bool) := {p | p.2 = true ↔ ∀ x ∈ p.1, 0 < x}

/-- Unfolding lemma for `allPosSpec`. -/
theorem allPosSpec_def : allPosSpec = {p | p.2 = true ↔ ∀ x ∈ p.1, 0 < x} := by rfl

/-- Membership in `allPosSpec`. -/
@[simp, grind =] lemma mem_allPosSpec_iff {l : Stream'.Seq ℤ} {b : Bool} :
    (l, b) ∈ allPosSpec ↔ (b = true ↔ ∀ x ∈ l, 0 < x) := Iff.rfl

/-- `(constOneSeq, true)` is not inductively derivable in `allPosRules`. -/
theorem constOneSeq_true_notMem_ind_allPosRules : (constOneSeq, true) ∉ allPosRules.ind := by
  intro h
  have hc : allPosRules.IsClosed {p : Stream'.Seq ℤ × Bool | p.2 = true → p.1.Terminates} := by
    rw [InferenceSystem.isClosed_iff_forall]
    rintro r (rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩) hprem
    · exact fun _ ↦ Stream'.Seq.terminates_nil
    · exact fun ht ↦ False.elim (by cases ht)
    · exact fun ht ↦ Stream'.Seq.terminates_cons_iff.mpr (hprem rfl ht)
  exact not_terminates_constOneSeq (InferenceSystem.ind_principle hc h rfl)

/-- Both `(constOneSeq, true)` and `(constOneSeq, false)` belong to `allPosRules.coind`. -/
theorem constOneSeq_mem_coind_allPosRules (b : Bool) : (constOneSeq, b) ∈ allPosRules.coind := by
  have hc : allPosRules.IsConsistent {(constOneSeq, b)} := by
    rintro p rfl; exact ⟨⟨{(constOneSeq, b)}, (Stream'.Seq.cons 1 constOneSeq, b)⟩,
      Or.inr (Or.inr ⟨1, constOneSeq, b, by omega, rfl⟩), Set.Subset.rfl,
      congrArg (fun s ↦ (s, b)) constOneSeq_eq_cons.symm⟩
  exact InferenceSystem.coind_principle hc rfl

private lemma allPos_false_mem_ind_of_get? {x : ℤ} (hx : x ≤ 0) :
    ∀ (n : ℕ) (l : Stream'.Seq ℤ), l.get? n = some x →
      (l, false) ∈ (allPosRules.extendWith allPosCoaxioms).ind
  | 0, l, hl => by
    rw [Stream'.Seq.head_eq_some hl]
    exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (Stream'.Seq.cons x l.tail, false),
      InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inl ⟨x, l.tail, hx, rfl⟩)),
      Set.empty_subset _, rfl⟩
  | n + 1, l, hl => by
    cases l with | nil => simp at hl | cons y l' =>
      rw [Stream'.Seq.get?_cons_succ] at hl; by_cases hy : y ≤ 0
      · exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (Stream'.Seq.cons y l', false),
          InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inl ⟨y, l', hy, rfl⟩)),
          Set.empty_subset _, rfl⟩
      · exact InferenceSystem.isClosed_ind _ ⟨⟨{(l', false)}, (Stream'.Seq.cons y l', false)⟩,
          InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inr ⟨y, l', false, by omega, rfl⟩)),
          Set.singleton_subset_iff.mpr (allPos_false_mem_ind_of_get? hx n l' hl), rfl⟩

/-- Completeness of `(allPosRules, allPosCoaxioms)` via `InferenceSystem.bounded_coinduction`. -/
theorem allPos_completeness : allPosSpec ⊆ allPosRules.gen allPosCoaxioms := by
  have hcons : allPosRules.IsConsistent allPosSpec := by
    rintro ⟨l, b⟩ hspec; rw [mem_allPosSpec_iff] at hspec; cases l with
    | nil =>
      have hbt : b = true := hspec.mpr fun _ hm ↦ (Stream'.Seq.notMem_nil _ hm).elim; subst hbt
      exact ⟨InferenceRule.axiom (Stream'.Seq.nil, true), Or.inl rfl, Set.empty_subset _, rfl⟩
    | cons x l' =>
      by_cases hx : x ≤ 0
      · have hbf : b = false := by
          cases b <;> [rfl; exact False.elim (by
            have hpos := hspec.mp rfl x (Stream'.Seq.mem_cons x l'); omega)]
        subst hbf; exact ⟨InferenceRule.axiom (Stream'.Seq.cons x l', false),
          Or.inr (Or.inl ⟨x, l', hx, rfl⟩), Set.empty_subset _, rfl⟩
      · have hprem : (l', b) ∈ allPosSpec := by
          rw [mem_allPosSpec_iff]
          refine ⟨fun hb y hy ↦ hspec.mp hb y (Stream'.Seq.mem_cons_of_mem x hy), fun hall ↦ ?_⟩
          refine hspec.mpr fun y hy ↦ ?_
          rcases Stream'.Seq.mem_cons_iff.mp hy with rfl | hy <;> [omega; exact hall y hy]
        exact ⟨⟨{(l', b)}, (Stream'.Seq.cons x l', b)⟩,
          Or.inr (Or.inr ⟨x, l', b, by omega, rfl⟩), Set.singleton_subset_iff.mpr hprem, rfl⟩
  have hsub : allPosSpec ⊆ (allPosRules.extendWith allPosCoaxioms).ind := by
    rintro ⟨l, b⟩ hspec; rw [mem_allPosSpec_iff] at hspec; cases b
    · have hex : ∃ x ∈ l, x ≤ 0 := by
        by_contra hall; push Not at hall; exact Bool.noConfusion (hspec.mpr hall)
      obtain ⟨x, hx_mem, hx0⟩ := hex
      obtain ⟨n, hn⟩ := Stream'.Seq.mem_iff_exists_get?.mp hx_mem
      exact allPos_false_mem_ind_of_get? hx0 n l hn.symm
    · exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (l, true),
        InferenceSystem.axiom_mem_extendWith (mem_allPosCoaxioms_iff.mpr rfl),
        Set.empty_subset _, rfl⟩
  exact InferenceSystem.bounded_coinduction hcons hsub

private lemma not_exists_approxProofTree_allPos_of_get?_le_zero {x : ℤ} (hx : x ≤ 0) :
    ∀ (n : ℕ) (l : Stream'.Seq ℤ), l.get? n = some x →
      ¬ ∃ t : CITree (Stream'.Seq ℤ × Bool),
        IsApproxProofTree allPosRules allPosCoaxioms (n + 1) t ∧ t.root = (l, true)
  | 0, l, hl, ⟨t, ht, hroot⟩ => by
    have hr := isApproxProofTree_rule_lt ht t.paths.root_mem (by simp)
    rw [CITree.nodeLabel_nil, hroot] at hr
    rcases hr with heq | ⟨_, _, _, heq⟩ | ⟨x₀, l₀, _, hx₀, heq⟩
    · have h0 : l = Stream'.Seq.nil := congrArg (fun r ↦ r.conclusion.1) heq
      rw [h0, Stream'.Seq.get?_nil] at hl; contradiction
    · exact Bool.noConfusion (congrArg (fun r ↦ r.conclusion.2) heq)
    · have h0 : l = Stream'.Seq.cons x₀ l₀ := congrArg (fun r ↦ r.conclusion.1) heq
      rw [h0, Stream'.Seq.get?_cons_zero] at hl; injection hl with hxx₀; omega
  | n + 1, l, hl, ⟨t, ht, hroot⟩ => by
    have hr := isApproxProofTree_rule_lt ht t.paths.root_mem (by simp)
    rw [CITree.nodeLabel_nil, hroot] at hr
    rcases hr with heq | ⟨_, _, _, heq⟩ | ⟨x₀, l₀, b₀, _, heq⟩
    · have h0 : l = Stream'.Seq.nil := congrArg (fun r ↦ r.conclusion.1) heq
      rw [h0, Stream'.Seq.get?_nil] at hl; contradiction
    · exact Bool.noConfusion (congrArg (fun r ↦ r.conclusion.2) heq)
    · have hl_cons : l = Stream'.Seq.cons x₀ l₀ := congrArg (fun r ↦ r.conclusion.1) heq
      have hb₀ : true = b₀ := congrArg (fun r ↦ r.conclusion.2) heq; subst hb₀
      have hchl : t.children [] = {(l₀, true)} := congrArg InferenceRule.premises heq
      have hmem_path : [(l₀, true)] ∈ t.paths := by
        change (l₀, true) ∈ t.children []; rw [hchl]; rfl
      have hsub := ht.subtree [(l₀, true)] hmem_path (by simp)
      rw [List.length_singleton, Nat.add_sub_cancel] at hsub
      exact not_exists_approxProofTree_allPos_of_get?_le_zero hx n l₀
        (by rwa [hl_cons, Stream'.Seq.get?_cons_succ] at hl)
        ⟨t.subtree [(l₀, true)] hmem_path, hsub, by simp⟩

private lemma not_exists_approxProofTree_allPos_false_of_pos {l : Stream'.Seq ℤ}
    (hpos : ∀ x ∈ l, 0 < x) : ¬ ∃ t : CITree (Stream'.Seq ℤ × Bool),
      IsApproxProofTree allPosRules allPosCoaxioms 0 t ∧ t.root = (l, false) := by
  intro hex
  have hmem := (mem_iterate_op_ind_extendWith_iff_exists_approxProofTree
    allPosRules allPosCoaxioms 0 (l, false)).mpr hex
  rw [Function.iterate_zero_apply] at hmem
  have hc : (allPosRules.extendWith allPosCoaxioms).IsClosed
      {p : Stream'.Seq ℤ × Bool | p.2 = false → ∃ x ∈ p.1, x ≤ 0} := by
    rw [InferenceSystem.isClosed_iff_forall]
    rintro r ((rfl | ⟨x, s, hx, rfl⟩ | ⟨x, s, _, _, rfl⟩) | ⟨c, hc, rfl⟩) hprem
    · simp
    · exact fun _ ↦ ⟨x, Stream'.Seq.mem_cons x s, hx⟩
    · exact fun hb ↦ let ⟨y, hy, hy0⟩ := hprem rfl hb; ⟨y, Stream'.Seq.mem_cons_of_mem x hy, hy0⟩
    · exact fun hb ↦ False.elim (by cases hc.symm.trans hb)
  obtain ⟨x, hx_mem, hx0⟩ := InferenceSystem.ind_principle hc hmem rfl; have := hpos x hx_mem; omega

/-- Every invalid judgement `(l, b) ∉ allPosSpec` fails to have an approximated proof tree at
some level `n`. -/
theorem allPos_not_exists_approxProofTree_of_notMem_spec {l : Stream'.Seq ℤ} {b : Bool}
    (hnot : (l, b) ∉ allPosSpec) :
    ∃ n : ℕ, ¬ ∃ t : CITree (Stream'.Seq ℤ × Bool),
      IsApproxProofTree allPosRules allPosCoaxioms n t ∧ t.root = (l, b) := by
  rw [mem_allPosSpec_iff] at hnot; cases b
  · have hpos : ∀ x ∈ l, 0 < x := by
      by_contra hneg; push Not at hneg; obtain ⟨x, hx, hx0⟩ := hneg
      exact hnot ⟨fun h ↦ Bool.noConfusion h, fun hall ↦ by have := hall x hx; omega⟩
    exact ⟨0, not_exists_approxProofTree_allPos_false_of_pos hpos⟩
  · have hneg : ∃ x ∈ l, x ≤ 0 := by
      by_contra hall; push Not at hall; exact hnot ⟨fun _ x hx ↦ hall x hx, fun _ ↦ rfl⟩
    obtain ⟨x, hx_mem, hx0⟩ := hneg
    obtain ⟨n, hn⟩ := Stream'.Seq.mem_iff_exists_get?.mp hx_mem
    exact ⟨n + 1, not_exists_approxProofTree_allPos_of_get?_le_zero hx0 n l hn.symm⟩

/-- Soundness of `(allPosRules, allPosCoaxioms)` via approximated proof trees. -/
theorem allPos_soundness : allPosRules.gen allPosCoaxioms ⊆ allPosSpec := by
  rintro ⟨l, b⟩ hgen; by_contra hnot
  obtain ⟨n, hno⟩ := allPos_not_exists_approxProofTree_of_notMem_spec hnot
  exact hno ((mem_iterate_op_ind_extendWith_iff_exists_approxProofTree
    allPosRules allPosCoaxioms n (l, b)).mp
    (Set.mem_iInter.mp (InferenceSystem.gen_subset_iInter_iterate _ _ hgen) n))

/-- Exact characterization of `allPosRules.gen allPosCoaxioms`. -/
theorem mem_gen_allPosRules_iff (l : Stream'.Seq ℤ) (b : Bool) :
    (l, b) ∈ allPosRules.gen allPosCoaxioms ↔ (b = true ↔ ∀ x ∈ l, 0 < x) :=
  ⟨fun h ↦ allPos_soundness h, fun h ↦ allPos_completeness h⟩

end AllPos

/-! ### Maximum element `maxElem` -/

section MaxElem

/-- Inference rules for the judgement `maxElem(l, x)` on `Stream'.Seq ℤ × ℤ`. -/
def maxElemRules : InferenceSystem (Stream'.Seq ℤ × ℤ) :=
  {r | (∃ x : ℤ, r = InferenceRule.axiom (Stream'.Seq.cons x Stream'.Seq.nil, x)) ∨
       (∃ (x y z : ℤ) (l : Stream'.Seq ℤ),
          z = max x y ∧ r = ⟨{(l, y)}, (Stream'.Seq.cons x l, z)⟩)}

/-- Unfolding lemma for `maxElemRules`. -/
theorem maxElemRules_def : maxElemRules =
    {r | (∃ x : ℤ, r = InferenceRule.axiom (Stream'.Seq.cons x Stream'.Seq.nil, x)) ∨
         (∃ (x y z : ℤ) (l : Stream'.Seq ℤ),
            z = max x y ∧ r = ⟨{(l, y)}, (Stream'.Seq.cons x l, z)⟩)} := by rfl

/-- Characterization of rule membership in `maxElemRules`. -/
@[simp, grind =] lemma mem_maxElemRules_iff {r : InferenceRule (Stream'.Seq ℤ × ℤ)} :
    r ∈ maxElemRules ↔ (∃ x : ℤ, r = InferenceRule.axiom (Stream'.Seq.cons x Stream'.Seq.nil, x)) ∨
      (∃ (x y z : ℤ) (l : Stream'.Seq ℤ),
         z = max x y ∧ r = ⟨{(l, y)}, (Stream'.Seq.cons x l, z)⟩) := Iff.rfl

/-- Coaxioms for `maxElemRules`: `(cons x l, x)` for all `x` and `l`. -/
def maxElemCoaxioms : Set (Stream'.Seq ℤ × ℤ) :=
  {p | ∃ (x : ℤ) (l : Stream'.Seq ℤ), p = (Stream'.Seq.cons x l, x)}

/-- Unfolding lemma for `maxElemCoaxioms`. -/
theorem maxElemCoaxioms_def : maxElemCoaxioms =
    {p | ∃ (x : ℤ) (l : Stream'.Seq ℤ), p = (Stream'.Seq.cons x l, x)} := by rfl

/-- Membership in `maxElemCoaxioms`. -/
@[simp, grind =] lemma mem_maxElemCoaxioms_iff {l : Stream'.Seq ℤ} {x : ℤ} :
    (l, x) ∈ maxElemCoaxioms ↔ ∃ l' : Stream'.Seq ℤ, l = Stream'.Seq.cons x l' := by
  simp [maxElemCoaxioms_def, Prod.ext_iff, eq_comm]

/-- Intended specification for `maxElem(l, x)`: `x ∈ l` and every element of `l` is `≤ x`. -/
def maxElemSpec : Set (Stream'.Seq ℤ × ℤ) := {p | p.2 ∈ p.1 ∧ ∀ y ∈ p.1, y ≤ p.2}

/-- Unfolding lemma for `maxElemSpec`. -/
theorem maxElemSpec_def : maxElemSpec = {p | p.2 ∈ p.1 ∧ ∀ y ∈ p.1, y ≤ p.2} := by rfl

/-- Membership in `maxElemSpec`. -/
@[simp, grind =] lemma mem_maxElemSpec_iff {l : Stream'.Seq ℤ} {x : ℤ} :
    (l, x) ∈ maxElemSpec ↔ x ∈ l ∧ ∀ y ∈ l, y ≤ x := Iff.rfl

/-- No judgement `(constOneSeq, x)` belongs to `maxElemRules.ind`. -/
theorem not_exists_constOneSeq_mem_ind_maxElemRules :
    ¬ ∃ x : ℤ, (constOneSeq, x) ∈ maxElemRules.ind := by
  rintro ⟨x, hx⟩
  have hc : maxElemRules.IsClosed {p : Stream'.Seq ℤ × ℤ | p.1.Terminates} := by
    rw [InferenceSystem.isClosed_iff_forall]; rintro r (⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩) hprem
    · exact Stream'.Seq.terminates_cons_iff.mpr Stream'.Seq.terminates_nil
    · exact Stream'.Seq.terminates_cons_iff.mpr (hprem rfl)
  exact not_terminates_constOneSeq (InferenceSystem.ind_principle hc hx)

/-- `(constOneSeq, 2)` belongs to `maxElemRules.coind`, even though `2 ∉ constOneSeq`. -/
theorem constOneSeq_two_mem_coind_maxElemRules : (constOneSeq, (2 : ℤ)) ∈ maxElemRules.coind := by
  have hc : maxElemRules.IsConsistent {(constOneSeq, (2 : ℤ))} := by
    rintro p rfl; exact ⟨⟨{(constOneSeq, (2 : ℤ))}, (Stream'.Seq.cons 1 constOneSeq, 2)⟩,
      Or.inr ⟨1, 2, 2, constOneSeq, by simp, rfl⟩, Set.Subset.rfl,
      congrArg (fun s ↦ (s, (2 : ℤ))) constOneSeq_eq_cons.symm⟩
  exact InferenceSystem.coind_principle hc rfl

private lemma exists_max_of_seq_bdd {l : Stream'.Seq ℤ} {b : ℤ} (hne : l ≠ Stream'.Seq.nil)
    (hb : ∀ y ∈ l, y ≤ b) : ∃ m ∈ l, ∀ y ∈ l, y ≤ m := by
  classical
  have hex0 : ∃ y, y ∈ l := by
    cases l with | nil => exact absurd rfl hne | cons a l' => exact ⟨a, Stream'.Seq.mem_cons a l'⟩
  have hP : ∃ k : ℕ, ∃ y ∈ l, b - y = k := by
    obtain ⟨y, hy⟩ := hex0
    exact ⟨(b - y).toNat, y, hy, (Int.toNat_of_nonneg (sub_nonneg.mpr (hb y hy))).symm⟩
  obtain ⟨m, hm_mem, _⟩ := Nat.find_spec hP; refine ⟨m, hm_mem, fun y hy ↦ ?_⟩
  have hnn : 0 ≤ b - y := sub_nonneg.mpr (hb y hy)
  have hmin := Int.ofNat_le.mpr (Nat.find_min' hP ⟨y, hy, (Int.toNat_of_nonneg hnn).symm⟩)
  rw [Int.toNat_of_nonneg hnn] at hmin; omega

private lemma mem_maxElem_bound_of_mem_gen :
    ∀ (k : ℕ) (l : Stream'.Seq ℤ) (x y : ℤ),
      l.get? k = some y → (l, x) ∈ maxElemRules.gen maxElemCoaxioms → y ≤ x
  | k, l, x, y, hl, hgen => by
    obtain ⟨r, ⟨a, rfl⟩ | ⟨a, w, z, l', hz, rfl⟩, hprem, hconc⟩ :=
      InferenceSystem.isConsistent_gen maxElemRules maxElemCoaxioms hgen
    · obtain ⟨rfl, rfl⟩ := hconc; cases k with
      | zero => rw [Stream'.Seq.get?_cons_zero] at hl; injection hl with hay; exact hay.symm.le
      | succ _ => rw [Stream'.Seq.get?_cons_succ, Stream'.Seq.get?_nil] at hl; contradiction
    · obtain ⟨rfl, rfl⟩ := hconc; cases k with
      | zero => rw [Stream'.Seq.get?_cons_zero] at hl; injection hl with hay
                rw [hz, ← hay]; exact le_max_left a w
      | succ k' => rw [Stream'.Seq.get?_cons_succ] at hl
                   exact (mem_maxElem_bound_of_mem_gen k' l' w y hl (hprem rfl)).trans
                     (hz ▸ le_max_right a w)

/-- Exact characterization of `maxElemRules.gen maxElemCoaxioms`. -/
theorem mem_gen_maxElemRules_iff (l : Stream'.Seq ℤ) (x : ℤ) :
    (l, x) ∈ maxElemRules.gen maxElemCoaxioms ↔ x ∈ l ∧ ∀ y ∈ l, y ≤ x := by
  constructor
  · intro hgen
    have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
    have hclosed : (maxElemRules.extendWith maxElemCoaxioms).IsClosed
        {p : Stream'.Seq ℤ × ℤ | p.2 ∈ p.1} := by
      rw [InferenceSystem.isClosed_iff_forall]
      rintro r ((⟨a, rfl⟩ | ⟨a, y, z, l', hz, rfl⟩) | ⟨c, hc, rfl⟩) hprem
      · exact Stream'.Seq.mem_cons a Stream'.Seq.nil
      · rw [hz]; rcases le_total a y with hay | hya
        · rw [max_eq_right hay]; exact Stream'.Seq.mem_cons_of_mem a (hprem rfl)
        · rw [max_eq_left hya]; exact Stream'.Seq.mem_cons a l'
      · obtain ⟨a, l', rfl⟩ := hc; exact Stream'.Seq.mem_cons a l'
    refine ⟨InferenceSystem.ind_principle hclosed hind, fun y hy ↦ ?_⟩
    obtain ⟨k, hk⟩ := Stream'.Seq.mem_iff_exists_get?.mp hy
    exact mem_maxElem_bound_of_mem_gen k l x y hk.symm hgen
  · intro hspec
    have hcons : maxElemRules.IsConsistent maxElemSpec := by
      rintro ⟨s, m⟩ hmem; rw [mem_maxElemSpec_iff] at hmem; obtain ⟨hm_mem, hm_le⟩ := hmem
      cases s with
      | nil => exact False.elim (Stream'.Seq.notMem_nil m hm_mem)
      | cons a s' => cases s' with
        | nil =>
          have hma : m = a := by simpa [Stream'.Seq.mem_cons_iff] using hm_mem
          subst hma; exact ⟨InferenceRule.axiom (Stream'.Seq.cons m Stream'.Seq.nil, m),
            Or.inl ⟨m, rfl⟩, Set.empty_subset _, rfl⟩
        | cons b s'' =>
          obtain ⟨m', hm'_mem, hm'_le⟩ := exists_max_of_seq_bdd Stream'.Seq.cons_ne_nil
            fun y hy ↦ hm_le y (Stream'.Seq.mem_cons_of_mem a hy)
          have ha_le : a ≤ m := hm_le a (Stream'.Seq.mem_cons a _)
          have hm'_le_m : m' ≤ m := hm_le m' (Stream'.Seq.mem_cons_of_mem a hm'_mem)
          have hm_eq : m = max a m' := by
            rcases Stream'.Seq.mem_cons_iff.mp hm_mem with rfl | hm_in
            · exact (max_eq_left hm'_le_m).symm
            · exact le_antisymm ((hm'_le m hm_in).trans (le_max_right a m')) (max_le ha_le hm'_le_m)
          exact ⟨⟨{(Stream'.Seq.cons b s'', m')}, (Stream'.Seq.cons a (Stream'.Seq.cons b s''), m)⟩,
            Or.inr ⟨a, m', m, Stream'.Seq.cons b s'', hm_eq, rfl⟩,
            Set.singleton_subset_iff.mpr ⟨hm'_mem, hm'_le⟩, rfl⟩
    have hsub : maxElemSpec ⊆ (maxElemRules.extendWith maxElemCoaxioms).ind := by
      rintro ⟨s, m⟩ hmem; rw [mem_maxElemSpec_iff] at hmem; obtain ⟨hm_mem, hm_le⟩ := hmem
      refine Stream'.Seq.mem_rec_on hm_mem
        (C := fun t ↦ (∀ y ∈ t, y ≤ m) →
          (t, m) ∈ (maxElemRules.extendWith maxElemCoaxioms).ind) ?_ hm_le
      intro a t hstep hall_t; by_cases hma : m = a
      · subst hma
        exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (Stream'.Seq.cons m t, m),
          InferenceSystem.axiom_mem_extendWith ⟨m, t, rfl⟩, Set.empty_subset _, rfl⟩
      · exact InferenceSystem.isClosed_ind _ ⟨⟨{(t, m)}, (Stream'.Seq.cons a t, m)⟩,
          InferenceSystem.subset_extendWith _ _ (Or.inr ⟨a, m, m, t,
            (max_eq_right (hall_t a (Stream'.Seq.mem_cons a t))).symm, rfl⟩),
          Set.singleton_subset_iff.mpr
            (hstep.resolve_left hma fun y hy ↦ hall_t y (Stream'.Seq.mem_cons_of_mem a hy)), rfl⟩
    exact InferenceSystem.bounded_coinduction hcons hsub hspec

end MaxElem

/-! ### List carrier `elems` -/

section Elems

/-- Inference rules for the judgement `elems(l, S)` on `Stream'.Seq ℤ × Set ℤ`. -/
def elemsRules : InferenceSystem (Stream'.Seq ℤ × Set ℤ) :=
  {r | r = InferenceRule.axiom (Stream'.Seq.nil, (∅ : Set ℤ)) ∨
       (∃ (x : ℤ) (l : Stream'.Seq ℤ) (S : Set ℤ),
          r = ⟨{(l, S)}, (Stream'.Seq.cons x l, insert x S)⟩)}

/-- Unfolding lemma for `elemsRules`. -/
theorem elemsRules_def : elemsRules =
    {r | r = InferenceRule.axiom (Stream'.Seq.nil, (∅ : Set ℤ)) ∨
         (∃ (x : ℤ) (l : Stream'.Seq ℤ) (S : Set ℤ),
            r = ⟨{(l, S)}, (Stream'.Seq.cons x l, insert x S)⟩)} := by rfl

/-- Characterization of rule membership in `elemsRules`. -/
@[simp, grind =] lemma mem_elemsRules_iff {r : InferenceRule (Stream'.Seq ℤ × Set ℤ)} :
    r ∈ elemsRules ↔ r = InferenceRule.axiom (Stream'.Seq.nil, (∅ : Set ℤ)) ∨
      (∃ (x : ℤ) (l : Stream'.Seq ℤ) (S : Set ℤ),
         r = ⟨{(l, S)}, (Stream'.Seq.cons x l, insert x S)⟩) := Iff.rfl

/-- Coaxioms for `elemsRules`: `(l, ∅)` for every list `l`. -/
def elemsCoaxioms : Set (Stream'.Seq ℤ × Set ℤ) := {p | p.2 = ∅}

/-- Unfolding lemma for `elemsCoaxioms`. -/
theorem elemsCoaxioms_def : elemsCoaxioms = {p | p.2 = ∅} := by rfl

/-- Membership in `elemsCoaxioms`. -/
@[simp, grind =] lemma mem_elemsCoaxioms_iff {l : Stream'.Seq ℤ} {S : Set ℤ} :
    (l, S) ∈ elemsCoaxioms ↔ S = ∅ := Iff.rfl

/-- Intended specification for `elems(l, S)`: `S` is finite and equals `{x | x ∈ l}`. -/
def elemsSpec : Set (Stream'.Seq ℤ × Set ℤ) := {p | p.2.Finite ∧ p.2 = {x | x ∈ p.1}}

/-- Unfolding lemma for `elemsSpec`. -/
theorem elemsSpec_def : elemsSpec = {p | p.2.Finite ∧ p.2 = {x | x ∈ p.1}} := by rfl

/-- Membership in `elemsSpec`. -/
@[simp, grind =] lemma mem_elemsSpec_iff {l : Stream'.Seq ℤ} {S : Set ℤ} :
    (l, S) ∈ elemsSpec ↔ S.Finite ∧ S = {x | x ∈ l} := Iff.rfl

private lemma mem_elems_of_get?_mem_gen :
    ∀ (k : ℕ) (l : Stream'.Seq ℤ) (S : Set ℤ) (x : ℤ),
      l.get? k = some x → (l, S) ∈ elemsRules.gen elemsCoaxioms → x ∈ S
  | k, l, S, x, hl, hgen => by
    obtain ⟨r, rfl | ⟨a, l', S', rfl⟩, hprem, hconc⟩ :=
      InferenceSystem.isConsistent_gen elemsRules elemsCoaxioms hgen
    · have hnil : Stream'.Seq.nil = l := congrArg Prod.fst hconc
      rw [← hnil, Stream'.Seq.get?_nil] at hl; contradiction
    · have hl_eq : Stream'.Seq.cons a l' = l := congrArg Prod.fst hconc
      have hS_eq : insert a S' = S := congrArg Prod.snd hconc
      rw [← hl_eq] at hl; rw [← hS_eq]; cases k with
      | zero =>
        rw [Stream'.Seq.get?_cons_zero] at hl; injection hl with h; exact h ▸ Set.mem_insert a S'
      | succ k' =>
        rw [Stream'.Seq.get?_cons_succ] at hl
        exact Set.mem_insert_of_mem a (mem_elems_of_get?_mem_gen k' l' S' x hl (hprem rfl))

private lemma elems_prefix_mem_ind_extendWith :
    ∀ (N : ℕ) (l : Stream'.Seq ℤ),
      (l, {x : ℤ | ∃ k < N, l.get? k = some x}) ∈ (elemsRules.extendWith elemsCoaxioms).ind
  | 0, l => by
    have hset : ({x : ℤ | ∃ k < 0, l.get? k = some x} : Set ℤ) = ∅ := by ext; simp
    rw [hset]; exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (l, ∅),
      InferenceSystem.axiom_mem_extendWith (mem_elemsCoaxioms_iff.mpr rfl), Set.empty_subset _, rfl⟩
  | N + 1, l => by
    cases l with
    | nil =>
      have hset : ({x : ℤ | ∃ k < N + 1, Stream'.Seq.nil.get? k = some x} : Set ℤ) = ∅ := by
        ext; simp
      rw [hset]; exact InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (Stream'.Seq.nil, ∅),
        InferenceSystem.subset_extendWith _ _ (Or.inl rfl), Set.empty_subset _, rfl⟩
    | cons b l' =>
      let S' : Set ℤ := {x : ℤ | ∃ k < N, l'.get? k = some x}
      have hset : ({x : ℤ | ∃ k < N + 1, (Stream'.Seq.cons b l').get? k = some x} : Set ℤ) =
          insert b S' := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, S']; constructor
        · rintro ⟨k, hk, hget⟩; cases k with
          | zero =>
            rw [Stream'.Seq.get?_cons_zero] at hget; injection hget with h; exact Or.inl h.symm
          | succ k' =>
            rw [Stream'.Seq.get?_cons_succ] at hget
            exact Or.inr ⟨k', Nat.lt_of_succ_lt_succ hk, hget⟩
        · rintro (hbx | ⟨k', hk', hget⟩)
          · exact ⟨0, Nat.zero_lt_succ N, hbx ▸ Stream'.Seq.get?_cons_zero b l'⟩
          · exact ⟨k' + 1, Nat.succ_lt_succ hk', by simpa using hget⟩
      rw [hset]; exact InferenceSystem.isClosed_ind _
        ⟨⟨{(l', S')}, (Stream'.Seq.cons b l', insert b S')⟩,
          InferenceSystem.subset_extendWith _ _ (Or.inr ⟨b, l', S', rfl⟩),
          Set.singleton_subset_iff.mpr (elems_prefix_mem_ind_extendWith N l'), rfl⟩

/-- Exact characterization of `elemsRules.gen elemsCoaxioms`. -/
theorem mem_gen_elemsRules_iff (l : Stream'.Seq ℤ) (S : Set ℤ) :
    (l, S) ∈ elemsRules.gen elemsCoaxioms ↔ S.Finite ∧ S = {x | x ∈ l} := by
  classical
  constructor
  · intro hgen
    have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
    have hclosed : (elemsRules.extendWith elemsCoaxioms).IsClosed
        {p : Stream'.Seq ℤ × Set ℤ | p.2.Finite ∧ p.2 ⊆ {x | x ∈ p.1}} := by
      rw [InferenceSystem.isClosed_iff_forall]
      rintro r ((rfl | ⟨x, s, S', rfl⟩) | ⟨⟨s, A⟩, hc, rfl⟩) hprem
      · exact ⟨Set.finite_empty, Set.empty_subset _⟩
      · obtain ⟨hfin, hsub⟩ := hprem rfl
        exact ⟨hfin.insert x, Set.insert_subset_iff.mpr ⟨Stream'.Seq.mem_cons x s,
          hsub.trans fun y hy ↦ Stream'.Seq.mem_cons_of_mem x hy⟩⟩
      · rw [mem_elemsCoaxioms_iff.mp hc]; exact ⟨Set.finite_empty, Set.empty_subset _⟩
    obtain ⟨hfin, hsub⟩ := InferenceSystem.ind_principle hclosed hind
    refine ⟨hfin, Set.Subset.antisymm hsub fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := Stream'.Seq.mem_iff_exists_get?.mp hx
    exact mem_elems_of_get?_mem_gen k l S x hk.symm hgen
  · intro hspec
    have hcons : elemsRules.IsConsistent elemsSpec := by
      rintro ⟨s, A⟩ hmem; rw [mem_elemsSpec_iff] at hmem; obtain ⟨hfin, rfl⟩ := hmem
      cases s with
      | nil =>
        have hnil : ({x : ℤ | x ∈ Stream'.Seq.nil} : Set ℤ) = ∅ := by ext; simp
        rw [hnil]
        exact ⟨InferenceRule.axiom (Stream'.Seq.nil, ∅), Or.inl rfl, Set.empty_subset _, rfl⟩
      | cons x s' =>
        have hins : ({y : ℤ | y ∈ Stream'.Seq.cons x s'} : Set ℤ) = insert x {y | y ∈ s'} := by
          ext y; simp [Stream'.Seq.mem_cons_iff]
        rw [hins]; exact ⟨⟨{(s', {y | y ∈ s'})}, (Stream'.Seq.cons x s', insert x {y | y ∈ s'})⟩,
          Or.inr ⟨x, s', {y | y ∈ s'}, rfl⟩, Set.singleton_subset_iff.mpr
            ⟨hfin.subset fun y hy ↦ Stream'.Seq.mem_cons_of_mem x hy, rfl⟩, rfl⟩
    have hsub : elemsSpec ⊆ (elemsRules.extendWith elemsCoaxioms).ind := by
      rintro ⟨s, A⟩ hmem; rw [mem_elemsSpec_iff] at hmem; obtain ⟨hfin, rfl⟩ := hmem
      let F : Finset ℤ := hfin.toFinset
      have hpos : ∀ x ∈ F, ∃ k : ℕ, s.get? k = some x := fun x hx ↦
        let ⟨k, hk⟩ := Stream'.Seq.mem_iff_exists_get?.mp (hfin.mem_toFinset.mp hx); ⟨k, hk.symm⟩
      let idx : ℤ → ℕ := fun x ↦ if hx : x ∈ F then Classical.choose (hpos x hx) + 1 else 0
      let N : ℕ := F.sup idx
      have hset_eq : ({x : ℤ | x ∈ s} : Set ℤ) = {x : ℤ | ∃ k < N, s.get? k = some x} := by
        ext x; constructor
        · intro hx
          have hxF : x ∈ F := hfin.mem_toFinset.mpr hx
          have hle : idx x ≤ N := Finset.le_sup hxF
          have hidx : idx x = Classical.choose (hpos x hxF) + 1 := by dsimp [idx]; split_ifs; rfl
          exact ⟨Classical.choose (hpos x hxF), by omega, Classical.choose_spec (hpos x hxF)⟩
        · rintro ⟨k, _, hget⟩; exact Stream'.Seq.get?_mem hget
      rw [hset_eq]; exact elems_prefix_mem_ind_extendWith N s
    exact InferenceSystem.bounded_coinduction hcons hsub hspec

/-- Specialization of `mem_gen_elemsRules_iff` to `constOneSeq`. -/
theorem constOneSeq_mem_gen_elemsRules_iff (S : Set ℤ) :
    (constOneSeq, S) ∈ elemsRules.gen elemsCoaxioms ↔ S = ({1} : Set ℤ) := by
  rw [mem_gen_elemsRules_iff]
  have hcar : ({x : ℤ | x ∈ constOneSeq} : Set ℤ) = ({1} : Set ℤ) := by ext; simp
  rw [hcar]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ Set.finite_singleton 1, h⟩⟩

/-- `(constOneSeq, {1, 2})` belongs to `elemsRules.coind`. -/
theorem constOneSeq_pair_mem_coind_elemsRules :
    (constOneSeq, ({1, 2} : Set ℤ)) ∈ elemsRules.coind := by
  have hc : elemsRules.IsConsistent {(constOneSeq, ({1, 2} : Set ℤ))} := by
    rintro p rfl
    have hins : insert (1 : ℤ) ({1, 2} : Set ℤ) = ({1, 2} : Set ℤ) := by ext; simp
    refine ⟨⟨{(constOneSeq, ({1, 2} : Set ℤ))},
        (Stream'.Seq.cons 1 constOneSeq, insert 1 ({1, 2} : Set ℤ))⟩,
      Or.inr ⟨1, constOneSeq, {1, 2}, rfl⟩, Set.Subset.rfl, ?_⟩
    simp only [hins]; exact congrArg (fun s ↦ (s, ({1, 2} : Set ℤ))) constOneSeq_eq_cons.symm
  exact InferenceSystem.coind_principle hc rfl

/-- `(constOneSeq, {1, 2})` does not belong to `elemsRules.gen elemsCoaxioms`. -/
theorem constOneSeq_pair_notMem_gen_elemsRules :
    (constOneSeq, ({1, 2} : Set ℤ)) ∉ elemsRules.gen elemsCoaxioms := by
  rw [constOneSeq_mem_gen_elemsRules_iff]; intro h
  have h2 : (2 : ℤ) ∈ ({1} : Set ℤ) := h ▸ by simp
  simp at h2

end Elems

/-! ### Graph reachability `visit` and concrete 3-node graph -/

section GraphVisit

private lemma getLast?_getD_cons {V : Type*} (v w : V) (p : List V) :
    (w :: p).getLast?.getD v = p.getLast?.getD w := by
  cases p with
  | nil => simp
  | cons x p' => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil x p')]

private lemma getLast_cons_eq {V : Type*} (v : V) (p : List V) :
    (v :: p).getLast (List.cons_ne_nil v p) = p.getLast?.getD v := by
  cases p with
  | nil => simp
  | cons w p' => simp [List.getLast?_eq_some_getLast (List.cons_ne_nil w p')]

namespace Digraph

/-- The set of vertices reachable from `v` in `G` along nonempty `IsGraphPath`s, specifying
`visit` reachability from **§2.1** (`coaxioms.tex:25-37`, distinct from Definition 4.2). -/
def reachableSet {V : Type*} (G : _root_.Digraph V) (v : V) : Set V :=
  {u : V | ∃ p : List V, Digraph.IsGraphPath G (v :: p) ∧ p.getLast?.getD v = u}

/-- Unfolding lemma for `Digraph.reachableSet` (§2.1, `coaxioms.tex:25-37`). -/
theorem reachableSet_def {V : Type*} (G : _root_.Digraph V) (v : V) : reachableSet G v =
    {u : V | ∃ p : List V, Digraph.IsGraphPath G (v :: p) ∧ p.getLast?.getD v = u} := by rfl

/-- Membership in `Digraph.reachableSet` (§2.1, `coaxioms.tex:25-37`). -/
@[simp, grind =] lemma mem_reachableSet_iff {V : Type*} {G : _root_.Digraph V} {v u : V} :
    u ∈ reachableSet G v ↔
      ∃ p : List V, Digraph.IsGraphPath G (v :: p) ∧ p.getLast?.getD v = u := Iff.rfl

/-- Every vertex is reachable from itself. -/
theorem self_mem_reachableSet {V : Type*} (G : _root_.Digraph V) (v : V) :
    v ∈ reachableSet G v := ⟨[], isGraphPath_singleton G v, rfl⟩

/-- Reachability along a single edge. -/
theorem reachableSet_step {V : Type*} {G : _root_.Digraph V} {v w u : V}
    (hvw : G.Adj v w) (hwu : u ∈ reachableSet G w) : u ∈ reachableSet G v := by
  obtain ⟨p, hp, hlast⟩ := hwu
  exact ⟨w :: p, isGraphPath_cons_cons.mpr ⟨hvw, hp⟩, (getLast?_getD_cons v w p).trans hlast⟩

/-- One-step decomposition of `Digraph.reachableSet` (§2.1, `coaxioms.tex:25-37`). -/
theorem reachableSet_eq_insert_biUnion {V : Type*} (G : _root_.Digraph V) (v : V) :
    reachableSet G v = insert v (⋃ w ∈ adjSet G v, reachableSet G w) := by
  ext u
  simp only [mem_reachableSet_iff, Set.mem_insert_iff, Set.mem_iUnion, mem_adjSet, exists_prop]
  constructor
  · rintro ⟨p, hp, hlast⟩; cases p with
    | nil => exact Or.inl hlast.symm
    | cons w p' => obtain ⟨hvw, hp'⟩ := isGraphPath_cons_cons.mp hp
                   exact Or.inr ⟨w, hvw, p', hp', (getLast?_getD_cons v w p').symm.trans hlast⟩
  · rintro (rfl | ⟨w, hvw, hw⟩); exacts [self_mem_reachableSet G u, reachableSet_step hvw hw]

end Digraph

/-- Inference rules for the graph reachability judgement `visit(v, S)` on `Digraph V`. -/
def visitRules {V : Type*} (G : _root_.Digraph V) : InferenceSystem (V × Set V) :=
  {r | ∃ (v : V) (f : V → Set V),
    r = ⟨(fun u ↦ (u, f u)) '' Digraph.adjSet G v,
         (v, insert v (⋃ u ∈ Digraph.adjSet G v, f u))⟩}

/-- Unfolding lemma for `visitRules`. -/
theorem visitRules_def {V : Type*} (G : _root_.Digraph V) : visitRules G =
    {r | ∃ (v : V) (f : V → Set V),
      r = ⟨(fun u ↦ (u, f u)) '' Digraph.adjSet G v,
           (v, insert v (⋃ u ∈ Digraph.adjSet G v, f u))⟩} := by rfl

/-- Characterization of rule membership in `visitRules`. -/
@[simp, grind =] lemma mem_visitRules_iff {V : Type*} {G : _root_.Digraph V}
    {r : InferenceRule (V × Set V)} :
    r ∈ visitRules G ↔ ∃ (v : V) (f : V → Set V),
      r = ⟨(fun u ↦ (u, f u)) '' Digraph.adjSet G v,
           (v, insert v (⋃ u ∈ Digraph.adjSet G v, f u))⟩ := Iff.rfl

/-- Coaxioms for `visitRules`: `(v, ∅)` for every vertex `v : V`. -/
def visitCoaxioms (V : Type*) : Set (V × Set V) := {p | p.2 = ∅}

/-- Unfolding lemma for `visitCoaxioms`. -/
theorem visitCoaxioms_def (V : Type*) : visitCoaxioms V = {p | p.2 = ∅} := by rfl

/-- Membership in `visitCoaxioms`. -/
@[simp, grind =] lemma mem_visitCoaxioms_iff {V : Type*} {v : V} {S : Set V} :
    (v, S) ∈ visitCoaxioms V ↔ S = ∅ := Iff.rfl

private def visitApprox {V : Type*} (G : _root_.Digraph V) : ℕ → V → Set V
  | 0, _ => ∅
  | n + 1, v => insert v (⋃ u ∈ Digraph.adjSet G v, visitApprox G n u)

private lemma visitApprox_mem_ind_extendWith {V : Type*} (G : _root_.Digraph V) :
    ∀ (n : ℕ) (v : V), (v, visitApprox G n v) ∈ ((visitRules G).extendWith (visitCoaxioms V)).ind
  | 0, v => InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (v, ∅),
      InferenceSystem.axiom_mem_extendWith (mem_visitCoaxioms_iff.mpr rfl), Set.empty_subset _, rfl⟩
  | n + 1, v => InferenceSystem.isClosed_ind _
      ⟨⟨(fun u ↦ (u, visitApprox G n u)) '' Digraph.adjSet G v,
          (v, insert v (⋃ u ∈ Digraph.adjSet G v, visitApprox G n u))⟩,
        InferenceSystem.subset_extendWith _ _ ⟨v, visitApprox G n, rfl⟩,
        fun _ ⟨u, _, hu⟩ ↦ hu ▸ visitApprox_mem_ind_extendWith G n u, rfl⟩

private lemma mem_visitApprox_iff {V : Type*} (G : _root_.Digraph V) :
    ∀ (n : ℕ) (v u : V), u ∈ visitApprox G n v ↔
      ∃ p : List V, p.length < n ∧ Digraph.IsGraphPath G (v :: p) ∧ p.getLast?.getD v = u
  | 0, _, _ => by simp [visitApprox]
  | n + 1, v, u => by
    simp only [visitApprox, Set.mem_insert_iff, Set.mem_iUnion, Digraph.mem_adjSet, exists_prop]
    constructor
    · rintro (rfl | ⟨w, hvw, hwu⟩)
      · exact ⟨[], Nat.zero_lt_succ n, Digraph.isGraphPath_singleton G u, rfl⟩
      · obtain ⟨p', hlen, hp', hlast⟩ := (mem_visitApprox_iff G n w u).mp hwu
        exact ⟨w :: p', Nat.succ_lt_succ hlen, Digraph.isGraphPath_cons_cons.mpr ⟨hvw, hp'⟩,
          (getLast?_getD_cons v w p').trans hlast⟩
    · rintro ⟨p, hlen, hp, hlast⟩; cases p with
      | nil => exact Or.inl hlast.symm
      | cons w p' => obtain ⟨hvw, hp'⟩ := Digraph.isGraphPath_cons_cons.mp hp
                     exact Or.inr ⟨w, hvw, (mem_visitApprox_iff G n w u).mpr
                       ⟨p', Nat.lt_of_succ_lt_succ hlen, hp',
                         (getLast?_getD_cons v w p').symm.trans hlast⟩⟩

private lemma visit_path_trim {V : Type*} {G : _root_.Digraph V} (u : V) :
    ∀ (n : ℕ) (v : V) (p : List V), p.length ≤ n →
      Digraph.IsGraphPath G (v :: p) → p.getLast?.getD v = u →
        ∃ q : List V, (v :: q).Nodup ∧ Digraph.IsGraphPath G (v :: q) ∧ q.getLast?.getD v = u
  | 0, v, p, hlen, hp, hlast => by
    obtain rfl := List.length_eq_zero_iff.mp (Nat.le_zero.mp hlen); exact ⟨[], by simp, hp, hlast⟩
  | _ + 1, v, [], _, hp, hlast => ⟨[], by simp, hp, hlast⟩
  | n + 1, v, w :: p', hlen, hp, hlast => by
    obtain ⟨hvw, hp'⟩ := Digraph.isGraphPath_cons_cons.mp hp
    obtain ⟨q', hq'_nodup, hq'_path, hq'_last⟩ := visit_path_trim u n w p'
      (by simp at hlen; omega) hp' ((getLast?_getD_cons v w p').symm.trans hlast)
    by_cases hv : v ∈ w :: q'
    · obtain ⟨s, t, hst⟩ := List.mem_iff_append.mp hv
      have h_app : (s ++ v :: t).getLast (by simp) = (v :: t).getLast (List.cons_ne_nil v t) :=
        List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil v t)
      have hlast_vt : t.getLast?.getD v = u := by
        rw [← getLast_cons_eq, ← h_app]
        have h1 : (w :: q').getLast (List.cons_ne_nil w q') = u :=
          (getLast_cons_eq w q').trans hq'_last
        simpa [hst] using h1
      exact ⟨t, (hst ▸ hq'_nodup).sublist (List.suffix_append s (v :: t)).sublist,
        Digraph.isGraphPath_append_right (List.cons_ne_nil v t) (hst ▸ hq'_path), hlast_vt⟩
    · exact ⟨w :: q', List.nodup_cons.mpr ⟨hv, hq'_nodup⟩,
        Digraph.isGraphPath_cons_cons.mpr ⟨hvw, hq'_path⟩,
        (getLast?_getD_cons v w q').trans hq'_last⟩

private lemma visit_reachable_mem_of_mem_gen {V : Type*} {G : _root_.Digraph V} :
    ∀ (p : List V) (v u : V) (S : Set V),
      Digraph.IsGraphPath G (v :: p) → p.getLast?.getD v = u →
      (v, S) ∈ (visitRules G).gen (visitCoaxioms V) → u ∈ S
  | [], v, u, S, _, hlast, hgen => by
    obtain rfl : v = u := by simpa using hlast
    obtain ⟨r, ⟨v', f, rfl⟩, _, hconc⟩ :=
      InferenceSystem.isConsistent_gen (visitRules G) (visitCoaxioms V) hgen
    have hv' : v' = v := congrArg Prod.fst hconc
    have hS' : insert v' (⋃ u ∈ Digraph.adjSet G v', f u) = S := congrArg Prod.snd hconc
    subst hv'; subst hS'; exact Set.mem_insert v' _
  | w :: p', v, u, S, hp, hlast, hgen => by
    obtain ⟨hvw, hp'⟩ := Digraph.isGraphPath_cons_cons.mp hp
    obtain ⟨r, ⟨v', f, rfl⟩, hprem, hconc⟩ :=
      InferenceSystem.isConsistent_gen (visitRules G) (visitCoaxioms V) hgen
    have hv' : v' = v := congrArg Prod.fst hconc
    have hS' : insert v' (⋃ u ∈ Digraph.adjSet G v', f u) = S := congrArg Prod.snd hconc
    subst hv'; subst hS'
    have ih := visit_reachable_mem_of_mem_gen p' w u (f w) hp'
      ((getLast?_getD_cons v' w p').symm.trans hlast) (hprem ⟨w, hvw, rfl⟩)
    exact Set.mem_insert_of_mem v' (Set.mem_biUnion hvw ih)

/-- Soundness and completeness of `(visitRules G, visitCoaxioms V)` when out-neighborhoods in `G`
are finite. -/
theorem mem_gen_visitRules_iff {V : Type*} {G : _root_.Digraph V}
    (hfin : ∀ v : V, (Digraph.adjSet G v).Finite) (v : V) (S : Set V) :
    (v, S) ∈ (visitRules G).gen (visitCoaxioms V) ↔
      S.Finite ∧ S = Digraph.reachableSet G v := by
  classical
  constructor
  · intro hgen
    have hind := InferenceSystem.gen_subset_ind_extendWith _ _ hgen
    let C : Set (V × Set V) := {p | p.2.Finite ∧ p.2 ⊆ Digraph.reachableSet G p.1}
    have hclosed : ((visitRules G).extendWith (visitCoaxioms V)).IsClosed C := by
      rw [InferenceSystem.isClosed_iff_forall]
      rintro r (⟨u, f, rfl⟩ | ⟨⟨u, A⟩, hc, rfl⟩) hprem
      · have hf : ∀ w ∈ Digraph.adjSet G u, (f w).Finite ∧ f w ⊆ Digraph.reachableSet G w :=
          fun w hw ↦ hprem ⟨w, hw, rfl⟩
        refine ⟨((hfin u).biUnion fun w hw ↦ (hf w hw).1).insert u, ?_⟩
        rw [Digraph.reachableSet_eq_insert_biUnion]
        exact Set.insert_subset_insert (Set.iUnion₂_subset fun w hw ↦
          (hf w hw).2.trans (Set.subset_biUnion_of_mem hw))
      · rw [mem_visitCoaxioms_iff.mp hc]; exact ⟨Set.finite_empty, Set.empty_subset _⟩
    obtain ⟨hS_fin, hS_sub⟩ := InferenceSystem.ind_principle hclosed hind
    refine ⟨hS_fin, Set.Subset.antisymm hS_sub fun u ⟨p, hp, hlast⟩ ↦
      visit_reachable_mem_of_mem_gen p v u S hp hlast hgen⟩
  · rintro ⟨hS_fin, rfl⟩
    let Spec : Set (V × Set V) :=
      {p | p.2 = Digraph.reachableSet G p.1 ∧ (Digraph.reachableSet G p.1).Finite}
    have hcons : (visitRules G).IsConsistent Spec := by
      rintro ⟨u, A⟩ hmem
      change A = Digraph.reachableSet G u ∧ (Digraph.reachableSet G u).Finite at hmem
      obtain ⟨rfl, hu_fin⟩ := hmem
      refine ⟨⟨(fun w ↦ (w, Digraph.reachableSet G w)) '' Digraph.adjSet G u,
          (u, insert u (⋃ w ∈ Digraph.adjSet G u, Digraph.reachableSet G w))⟩,
        ⟨u, Digraph.reachableSet G, rfl⟩, ?_,
        congrArg (Prod.mk u) (Digraph.reachableSet_eq_insert_biUnion G u).symm⟩
      rintro _ ⟨w, hw, rfl⟩; exact ⟨rfl, hu_fin.subset fun z hz ↦ Digraph.reachableSet_step hw hz⟩
    have hsub : Spec ⊆ ((visitRules G).extendWith (visitCoaxioms V)).ind := by
      rintro ⟨u, A⟩ hmem
      change A = Digraph.reachableSet G u ∧ (Digraph.reachableSet G u).Finite at hmem
      obtain ⟨rfl, hu_fin⟩ := hmem
      let N : ℕ := hu_fin.toFinset.card
      have heq : Digraph.reachableSet G u = visitApprox G N u := by
        ext z; constructor
        · rintro ⟨p, hp, hlast⟩
          obtain ⟨q, hnodup, hq_path, hq_last⟩ := visit_path_trim z p.length u p le_rfl hp hlast
          have hsub_fin : (u :: q).toFinset ⊆ hu_fin.toFinset := by
            intro w hw; rw [List.mem_toFinset] at hw; rw [hu_fin.mem_toFinset]
            obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hw
            cases k with
            | zero => have huw : u = w := by simpa using hget
                      exact huw ▸ Digraph.self_mem_reachableSet G u
            | succ k' =>
              have hk' : k' < q.length := Nat.lt_of_succ_lt_succ hk
              have hpref : u :: q.take (k' + 1) <+: u :: q := by
                simpa using List.take_prefix (k' + 1) q
              refine ⟨q.take (k' + 1),
                Digraph.isGraphPath_prefix (List.cons_ne_nil u _) hpref hq_path, ?_⟩
              have hlen_t : (q.take (k' + 1)).length = k' + 1 :=
                List.length_take_of_le (Nat.succ_le_of_lt hk')
              have hne_t : q.take (k' + 1) ≠ [] := fun h0 ↦ by rw [h0] at hlen_t; simp at hlen_t
              rw [List.getLast?_eq_some_getLast hne_t, Option.getD_some,
                List.getLast_eq_getElem hne_t]
              simpa [List.getElem_take, hlen_t] using hget
          have hcard : (u :: q).length ≤ N := by
            rw [← List.toFinset_card_of_nodup hnodup]; exact Finset.card_le_card hsub_fin
          exact (mem_visitApprox_iff G N u z).mpr ⟨q, by simpa using hcard, hq_path, hq_last⟩
        · intro hz; obtain ⟨q, _, hq_path, hq_last⟩ := (mem_visitApprox_iff G N u z).mp hz
          exact ⟨q, hq_path, hq_last⟩
      rw [heq]; exact visitApprox_mem_ind_extendWith G N u
    exact InferenceSystem.bounded_coinduction hcons hsub ⟨rfl, hS_fin⟩

/-- Vertices of the concrete 3-node graph. -/
inductive ConcreteNode : Type | a | b | c deriving DecidableEq

/-- The concrete 3-node directed graph with edges `a → b`, `b → a`, and isolated vertex `c`. -/
def concreteGraph : _root_.Digraph ConcreteNode where
  Adj u v := (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a)

/-- Adjacency characterization for `concreteGraph`. -/
@[simp, grind =] lemma concreteGraph_adj_iff (u v : ConcreteNode) :
    concreteGraph.Adj u v ↔ (u = .a ∧ v = .b) ∨ (u = .b ∧ v = .a) := Iff.rfl

/-- Out-neighborhood of `a` in `concreteGraph`. -/
@[simp] lemma concreteGraph_adjSet_a : Digraph.adjSet concreteGraph .a = {.b} := by
  ext v; cases v <;> simp

/-- Out-neighborhood of `b` in `concreteGraph`. -/
@[simp] lemma concreteGraph_adjSet_b : Digraph.adjSet concreteGraph .b = {.a} := by
  ext v; cases v <;> simp

/-- Out-neighborhood of `c` in `concreteGraph`. -/
@[simp] lemma concreteGraph_adjSet_c : Digraph.adjSet concreteGraph .c = ∅ := by
  ext v; cases v <;> simp

/-- Inference rules for `visit` on `concreteGraph`. -/
def concreteVisitRules : InferenceSystem (ConcreteNode × Set ConcreteNode) :=
  {r | (∃ N : Set ConcreteNode, r = ⟨{(.b, N)}, (.a, insert .a N)⟩) ∨
       (∃ N : Set ConcreteNode, r = ⟨{(.a, N)}, (.b, insert .b N)⟩) ∨
       r = InferenceRule.axiom (.c, ({.c} : Set ConcreteNode))}

/-- Unfolding lemma for `concreteVisitRules`. -/
theorem concreteVisitRules_def : concreteVisitRules =
    {r | (∃ N : Set ConcreteNode, r = ⟨{(.b, N)}, (.a, insert .a N)⟩) ∨
         (∃ N : Set ConcreteNode, r = ⟨{(.a, N)}, (.b, insert .b N)⟩) ∨
         r = InferenceRule.axiom (.c, ({.c} : Set ConcreteNode))} := by rfl

/-- Characterization of rule membership in `concreteVisitRules`. -/
@[simp, grind =] lemma mem_concreteVisitRules_iff
    {r : InferenceRule (ConcreteNode × Set ConcreteNode)} :
    r ∈ concreteVisitRules ↔ (∃ N : Set ConcreteNode, r = ⟨{(.b, N)}, (.a, insert .a N)⟩) ∨
      (∃ N : Set ConcreteNode, r = ⟨{(.a, N)}, (.b, insert .b N)⟩) ∨
      r = InferenceRule.axiom (.c, ({.c} : Set ConcreteNode)) := Iff.rfl

/-- `concreteVisitRules` coincides with `visitRules concreteGraph`. -/
theorem concreteVisitRules_eq_visitRules : concreteVisitRules = visitRules concreteGraph := by
  ext r; simp only [mem_concreteVisitRules_iff, mem_visitRules_iff]; constructor
  · rintro (⟨N, rfl⟩ | ⟨N, rfl⟩ | rfl)
    · refine ⟨.a, fun _ ↦ N, ?_⟩; ext <;> simp
    · refine ⟨.b, fun _ ↦ N, ?_⟩; ext <;> simp
    · refine ⟨.c, fun _ ↦ ∅, ?_⟩; ext <;> simp
  · rintro ⟨v, f, rfl⟩; cases v
    · refine Or.inl ⟨f .b, ?_⟩; ext <;> simp
    · refine Or.inr (Or.inl ⟨f .a, ?_⟩); ext <;> simp
    · refine Or.inr (Or.inr ?_); simp [InferenceRule.ext_iff]

/-- Coaxioms for `concreteVisitRules`: `(a, ∅)`, `(b, ∅)`, `(c, ∅)`. -/
def concreteVisitCoaxioms : Set (ConcreteNode × Set ConcreteNode) :=
  {(.a, ∅), (.b, ∅), (.c, ∅)}

/-- `concreteVisitCoaxioms` coincides with `visitCoaxioms ConcreteNode`. -/
@[simp] theorem concreteVisitCoaxioms_eq : concreteVisitCoaxioms = visitCoaxioms ConcreteNode := by
  ext ⟨v, S⟩; cases v <;> simp [concreteVisitCoaxioms, visitCoaxioms]

private lemma mem_op_concreteVisitRules_iff (T : Set (ConcreteNode × Set ConcreteNode))
    (v : ConcreteNode) (S : Set ConcreteNode) :
    (v, S) ∈ InferenceSystem.op concreteVisitRules T ↔
      (v = .a ∧ ∃ N, (.b, N) ∈ T ∧ S = insert .a N) ∨
      (v = .b ∧ ∃ N, (.a, N) ∈ T ∧ S = insert .b N) ∨ (v = .c ∧ S = {.c}) := by
  simp only [InferenceSystem.mem_op, mem_concreteVisitRules_iff]; constructor
  · rintro ⟨r, ⟨N, rfl⟩ | ⟨N, rfl⟩ | rfl, hprem, hconc⟩
    · obtain ⟨rfl, rfl⟩ := hconc; exact Or.inl ⟨rfl, N, hprem rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := hconc; exact Or.inr (Or.inl ⟨rfl, N, hprem rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ := hconc; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (⟨rfl, N, hN, rfl⟩ | ⟨rfl, N, hN, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨{(.b, N)}, (.a, insert .a N)⟩, Or.inl ⟨N, rfl⟩, Set.singleton_subset_iff.mpr hN, rfl⟩
    · exact ⟨⟨{(.a, N)}, (.b, insert .b N)⟩, Or.inr (Or.inl ⟨N, rfl⟩),
        Set.singleton_subset_iff.mpr hN, rfl⟩
    · exact ⟨InferenceRule.axiom (.c, {.c}), Or.inr (Or.inr rfl), Set.empty_subset _, rfl⟩

private lemma concrete_insert_ab :
    insert ConcreteNode.b ({ConcreteNode.a} : Set ConcreteNode) = {.a, .b} := by
  ext x; cases x <;> simp

private lemma concrete_insert_aab :
    insert ConcreteNode.a ({ConcreteNode.a, ConcreteNode.b} : Set ConcreteNode) = {.a, .b} := by
  ext x; cases x <;> simp

private lemma concrete_insert_bab :
    insert ConcreteNode.b ({ConcreteNode.a, ConcreteNode.b} : Set ConcreteNode) = {.a, .b} := by
  ext x; cases x <;> simp

/-- First iteration of the inductive phase for `concreteVisitRules` with coaxioms. -/
theorem concreteVisit_extendWith_iterate_one :
    (InferenceSystem.op (concreteVisitRules.extendWith concreteVisitCoaxioms))^[1] ∅ =
      {(.a, ∅), (.b, ∅), (.c, ∅), (.c, {.c})} := by
  rw [Function.iterate_one]; ext ⟨v, S⟩
  rw [InferenceSystem.op_extendWith_apply, Set.mem_union, mem_op_concreteVisitRules_iff,
    concreteVisitCoaxioms_eq, mem_visitCoaxioms_iff]
  cases v <;> simp; tauto

/-- Second iteration of the inductive phase for `concreteVisitRules` with coaxioms. -/
theorem concreteVisit_extendWith_iterate_two :
    (InferenceSystem.op (concreteVisitRules.extendWith concreteVisitCoaxioms))^[2] ∅ =
      {(.a, ∅), (.b, ∅), (.c, ∅), (.c, {.c}), (.a, {.a}), (.b, {.b})} := by
  rw [Function.iterate_succ_apply', concreteVisit_extendWith_iterate_one]; ext ⟨v, S⟩
  rw [InferenceSystem.op_extendWith_apply, Set.mem_union, mem_op_concreteVisitRules_iff,
    concreteVisitCoaxioms_eq, mem_visitCoaxioms_iff]
  cases v <;> simp [eq_comm] <;> tauto

/-- Third iteration of the inductive phase for `concreteVisitRules` with coaxioms. -/
theorem concreteVisit_extendWith_iterate_three :
    (InferenceSystem.op (concreteVisitRules.extendWith concreteVisitCoaxioms))^[3] ∅ =
      {(.a, ∅), (.b, ∅), (.c, ∅), (.c, {.c}), (.a, {.a}), (.b, {.b}),
       (.a, {.a, .b}), (.b, {.a, .b})} := by
  rw [Function.iterate_succ_apply', concreteVisit_extendWith_iterate_two]; ext ⟨v, S⟩
  rw [InferenceSystem.op_extendWith_apply, Set.mem_union, mem_op_concreteVisitRules_iff,
    concreteVisitCoaxioms_eq, mem_visitCoaxioms_iff]
  cases v <;> simp [concrete_insert_ab, eq_comm] <;> tauto

/-- Stabilization of the inductive phase at step 3: exact value of `ind (extendWith ...)`. -/
theorem concreteVisit_ind_extendWith_eq :
    (concreteVisitRules.extendWith concreteVisitCoaxioms).ind =
      {(.a, ∅), (.b, ∅), (.c, ∅), (.c, {.c}), (.a, {.a}), (.b, {.b}),
       (.a, {.a, .b}), (.b, {.a, .b})} := by
  let Iext := concreteVisitRules.extendWith concreteVisitCoaxioms
  let S₃ : Set (ConcreteNode × Set ConcreteNode) :=
    {(.a, ∅), (.b, ∅), (.c, ∅), (.c, {.c}), (.a, {.a}), (.b, {.b}),
     (.a, {.a, .b}), (.b, {.a, .b})}
  have hsub : S₃ ⊆ Iext.ind := by
    have h3 : S₃ = (InferenceSystem.op Iext)^[3] ∅ := concreteVisit_extendWith_iterate_three.symm
    rw [h3]
    have h1 : (InferenceSystem.op Iext)^[1] ∅ ⊆ Iext.ind :=
      (InferenceSystem.op_mono_set Iext (Set.empty_subset _)).trans
        (InferenceSystem.isClosed_ind Iext)
    have h2 : (InferenceSystem.op Iext)^[2] ∅ ⊆ Iext.ind := by
      rw [Function.iterate_succ_apply']
      exact (InferenceSystem.op_mono_set Iext h1).trans (InferenceSystem.isClosed_ind Iext)
    rw [Function.iterate_succ_apply']
    exact (InferenceSystem.op_mono_set Iext h2).trans (InferenceSystem.isClosed_ind Iext)
  have hclosed : Iext.IsClosed S₃ := by
    rintro ⟨v, S⟩ hv
    rw [InferenceSystem.op_extendWith_apply, Set.mem_union, mem_op_concreteVisitRules_iff,
      concreteVisitCoaxioms_eq, mem_visitCoaxioms_iff] at hv
    rcases hv with (⟨rfl, N, hN, rfl⟩ | ⟨rfl, N, hN, rfl⟩ | ⟨rfl, rfl⟩) | rfl
    · rcases hN with h | h | h | h | h | h | h | h
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · obtain rfl : N = ∅ := congrArg Prod.snd h; simp [S₃]
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · obtain rfl : N = {.b} := congrArg Prod.snd h
        simp [S₃]
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · obtain rfl : N = {.a, .b} := congrArg Prod.snd h
        rw [concrete_insert_aab]; simp [S₃]
    · rcases hN with h | h | h | h | h | h | h | h
      · obtain rfl : N = ∅ := congrArg Prod.snd h; simp [S₃]
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · obtain rfl : N = {.a} := congrArg Prod.snd h
        rw [concrete_insert_ab]; simp [S₃]
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
      · obtain rfl : N = {.a, .b} := congrArg Prod.snd h
        rw [concrete_insert_bab]; simp [S₃]
      · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
    · simp [S₃]
    · cases v <;> simp [S₃]
  exact Set.Subset.antisymm (InferenceSystem.ind_principle hclosed) hsub

private lemma mem_concreteInd_iff (v : ConcreteNode) (S : Set ConcreteNode) :
    (v, S) ∈ (concreteVisitRules.extendWith concreteVisitCoaxioms).ind ↔
      (v = .a ∧ (S = ∅ ∨ S = {.a} ∨ S = {.a, .b})) ∨
      (v = .b ∧ (S = ∅ ∨ S = {.b} ∨ S = {.a, .b})) ∨
      (v = .c ∧ (S = ∅ ∨ S = {.c})) := by
  rw [concreteVisit_ind_extendWith_eq]; cases v <;> simp

private lemma mem_op_concreteVisit_univ_iff (v : ConcreteNode) (S : Set ConcreteNode) :
    (v, S) ∈ InferenceSystem.op concreteVisitRules Set.univ ↔
      (v = .a ∧ ConcreteNode.a ∈ S) ∨ (v = .b ∧ ConcreteNode.b ∈ S) ∨
      (v = .c ∧ S = {.c}) := by
  rw [mem_op_concreteVisitRules_iff]
  constructor
  · rintro (⟨rfl, N, _, rfl⟩ | ⟨rfl, N, _, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  · rintro (⟨rfl, ha⟩ | ⟨rfl, hb⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, S, Set.mem_univ _, (Set.insert_eq_of_mem ha).symm⟩
    · exact Or.inr (Or.inl ⟨rfl, S, Set.mem_univ _, (Set.insert_eq_of_mem hb).symm⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- First iteration of the coinductive phase for `concreteVisitRules` restricted to
`ind (extendWith ...)`. -/
theorem concreteVisit_restrictTo_iterate_one :
    (InferenceSystem.op (concreteVisitRules.restrictTo
      (concreteVisitRules.extendWith concreteVisitCoaxioms).ind))^[1] Set.univ =
      {(.c, {.c}), (.a, {.a}), (.b, {.b}), (.a, {.a, .b}), (.b, {.a, .b})} := by
  rw [Function.iterate_one, InferenceSystem.op_restrictTo_apply]; ext ⟨v, S⟩
  rw [Set.mem_inter_iff, mem_op_concreteVisit_univ_iff, mem_concreteInd_iff]
  cases v <;> simp only [true_and, reduceCtorEq, false_and, or_self, or_false,
    Set.mem_insert_iff, Prod.mk.injEq, Set.mem_singleton_iff, false_or]
  · constructor
    · rintro ⟨ha, h0 | rfl | rfl⟩
      · simp [h0] at ha
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp
  · constructor
    · rintro ⟨hb, h0 | rfl | rfl⟩
      · simp [h0] at hb
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl) <;> simp
  · tauto

/-- Second iteration of the coinductive phase for `concreteVisitRules` restricted to
`ind (extendWith ...)`. -/
theorem concreteVisit_restrictTo_iterate_two :
    (InferenceSystem.op (concreteVisitRules.restrictTo
      (concreteVisitRules.extendWith concreteVisitCoaxioms).ind))^[2] Set.univ =
      {(.c, {.c}), (.a, {.a, .b}), (.b, {.a, .b})} := by
  rw [Function.iterate_succ_apply', concreteVisit_restrictTo_iterate_one,
    InferenceSystem.op_restrictTo_apply]; ext ⟨v, S⟩
  rw [Set.mem_inter_iff, mem_op_concreteVisitRules_iff, mem_concreteInd_iff]
  cases v <;> simp [concrete_insert_ab, eq_comm] <;> tauto

/-- Exact value of `concreteVisitRules.gen concreteVisitCoaxioms`. -/
theorem concreteVisit_gen_eq :
    concreteVisitRules.gen concreteVisitCoaxioms =
      {(.c, {.c}), (.a, {.a, .b}), (.b, {.a, .b})} := by
  rw [InferenceSystem.gen_def]
  let Ires := concreteVisitRules.restrictTo
    (concreteVisitRules.extendWith concreteVisitCoaxioms).ind
  let S₂ : Set (ConcreteNode × Set ConcreteNode) := {(.c, {.c}), (.a, {.a, .b}), (.b, {.a, .b})}
  have hsub1 : InferenceSystem.coind Ires ⊆ S₂ := by
    have h2 : S₂ = (InferenceSystem.op Ires)^[2] Set.univ :=
      concreteVisit_restrictTo_iterate_two.symm
    rw [h2]; have hfix := InferenceSystem.isFixedPt_coind Ires
    have h1 : InferenceSystem.coind Ires ⊆ (InferenceSystem.op Ires)^[1] Set.univ := by
      rw [Function.iterate_one, ← hfix]; exact InferenceSystem.op_mono_set Ires (Set.subset_univ _)
    rw [Function.iterate_succ_apply', ← hfix]; exact InferenceSystem.op_mono_set Ires h1
  have hcons : Ires.IsConsistent S₂ := by
    rintro ⟨v, S⟩ hv
    rw [InferenceSystem.op_restrictTo_apply, Set.mem_inter_iff, mem_op_concreteVisitRules_iff,
      concreteVisit_ind_extendWith_eq]
    rcases hv with h | h | h <;> obtain ⟨rfl, rfl⟩ := h
    · simp
    · exact ⟨Or.inl ⟨rfl, {.a, .b}, by simp [S₂], concrete_insert_aab.symm⟩, by simp⟩
    · exact ⟨Or.inr (Or.inl ⟨rfl, {.a, .b}, by simp [S₂], concrete_insert_bab.symm⟩), by simp⟩
  exact Set.Subset.antisymm hsub1 (InferenceSystem.coind_principle hcons)

/-- `(a, {a, b})` belongs to `concreteVisitRules.gen concreteVisitCoaxioms`. -/
theorem concreteVisit_a_mem_gen :
    (ConcreteNode.a, ({.a, .b} : Set ConcreteNode)) ∈
      concreteVisitRules.gen concreteVisitCoaxioms := by rw [concreteVisit_gen_eq]; simp

/-- `(b, {a, b})` belongs to `concreteVisitRules.gen concreteVisitCoaxioms`. -/
theorem concreteVisit_b_mem_gen :
    (ConcreteNode.b, ({.a, .b} : Set ConcreteNode)) ∈
      concreteVisitRules.gen concreteVisitCoaxioms := by rw [concreteVisit_gen_eq]; simp

/-- `(c, {c})` belongs to `concreteVisitRules.gen concreteVisitCoaxioms`. -/
theorem concreteVisit_c_mem_gen :
    (ConcreteNode.c, ({.c} : Set ConcreteNode)) ∈
      concreteVisitRules.gen concreteVisitCoaxioms := by rw [concreteVisit_gen_eq]; simp

/-- `(a, {a, b, c})` belongs to `concreteVisitRules.coind`. -/
theorem concreteVisit_a_abc_mem_coind :
    (ConcreteNode.a, ({.a, .b, .c} : Set ConcreteNode)) ∈ concreteVisitRules.coind := by
  let S : Set (ConcreteNode × Set ConcreteNode) :=
    {(ConcreteNode.a, {.a, .b, .c}), (ConcreteNode.b, {.a, .b, .c})}
  have hcons : concreteVisitRules.IsConsistent S := by
    rintro ⟨v, S'⟩ hv; rw [mem_op_concreteVisitRules_iff]
    rcases hv with h | h <;> obtain ⟨rfl, rfl⟩ := h
    · have heq : insert ConcreteNode.a ({.a, .b, .c} : Set ConcreteNode) = {.a, .b, .c} := by
        ext x; cases x <;> simp
      exact Or.inl ⟨rfl, {.a, .b, .c}, by simp [S], heq.symm⟩
    · have heq : insert ConcreteNode.b ({.a, .b, .c} : Set ConcreteNode) = {.a, .b, .c} := by
        ext x; cases x <;> simp
      exact Or.inr (Or.inl ⟨rfl, {.a, .b, .c}, by simp [S], heq.symm⟩)
  exact InferenceSystem.coind_principle hcons (Or.inl rfl)

/-- `(a, {a, b, c})` does not belong to `concreteVisitRules.gen concreteVisitCoaxioms`. -/
theorem concreteVisit_a_abc_notMem_gen :
    (ConcreteNode.a, ({.a, .b, .c} : Set ConcreteNode)) ∉
      concreteVisitRules.gen concreteVisitCoaxioms := by
  rw [concreteVisit_gen_eq]; rintro (h | h | h)
  · exact ConcreteNode.noConfusion (congrArg Prod.fst h)
  · have hS : ({ConcreteNode.a, .b, .c} : Set ConcreteNode) = {.a, .b} := congrArg Prod.snd h
    have hc : ConcreteNode.c ∈ ({ConcreteNode.a, .b} : Set ConcreteNode) := hS ▸ by simp
    simp at hc
  · exact ConcreteNode.noConfusion (congrArg Prod.fst h)

end GraphVisit

end Papers.arxiv_1808_02943
