module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dagnino, "Coaxioms: flexible
   coinductive definitions by inference systems", arXiv:1808.02943v5,
   https://arxiv.org/abs/1808.02943v5, DOI: https://doi.org/10.23638/LMCS-15(1:26)2019. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1808_02943.ProofTrees
public import Mathlib.Data.Stream.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Stream.Init

/-!
# Advanced Coaxiom Examples: Mutual Recursion and Real-Number Addition

This module formalizes Sections 6.1 and 6.2 from Francesco Dagnino's paper *Coaxioms: flexible
coinductive definitions by inference systems* (`arXiv:1808.02943v5`, DOI
`10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

- **Infinite `0`/`1` trees and mutual recursion (§6.1)**:
  - `ZeroOneTree`, `ZeroOneTree.root`, `ZeroOneTree.subtrees`, `ZeroOneTree.mk`,
    `ZeroOneTree.eta`, and `ZeroOneTree.HasZeroPath`.
  - Concrete mutual-corecursion trees `exampleTree₁`, `exampleTree₂` with
    `hasZeroPath_exampleTree₁` and `not_hasZeroPath_exampleTree₂`.
  - Naive mutually recursive system (`naiveZeroPathRules`, `naiveZeroPathCoaxioms`) and its
    unsoundness (`mem_gen_naiveZeroPath_isinZero`, `mem_gen_naiveZeroPath_pathZero_iff`,
    `exampleTree₂_mem_gen_naiveZeroPath`, `naiveZeroPath_unsound`).
  - Repaired stratified-free system (`zeroPathRules`, `zeroPathCoaxioms`) with completeness via
    `InferenceSystem.bounded_coinduction`, soundness (`gen_zeroPath_subset_spec`), and exact
    characterizations `mem_gen_zeroPath_pathZero_iff` and `mem_gen_zeroPath_isin_iff`.
- **Real-number addition in `[0, 1]` (§6.2)**:
  - `DigitSeq`, `realVal`, `summable_realVal`, `realVal_nonneg`, `realVal_le_one`, and
    `realVal_cons`.
  - `AddJudgement`, `addValidCarries`, `addRules`, `addCoaxioms`, completeness
    (`addSpec_subset_gen`), soundness via `IsApproxProofTree` and geometric error bounds
    (`approxProofTree_add_err_le`, `not_exists_approxProofTree_of_addErr_ge`,
    `gen_add_subset_addSpec`), and the characterizations `mem_gen_add_iff`,
    `mem_gen_add_iff_realVal`, and `carry_mem_addValidCarries_of_realVal_eq`.
  - Concrete derivations (`add_const_zero_const_nine_mem_gen`, `add_const_nine_const_zero_mem_gen`,
    `add_one_zeros_one_nines_mem_gen`, `add_one_nines_four_zeros_mem_gen`), necessity of carries
    outside `{0, 1}` (`add_one_zeros_one_nines_notMem_gen01`,
    `add_one_nines_four_zeros_notMem_gen01`), and the unsoundness counterexample when all integer
    carries are allowed as coaxioms (`add_const_zero_carry_one_mem_gen_univ`).

## Source correspondence

- `examples.tex` (`arXiv:1808.02943v5`, §6.1–§6.2):
  - `ZeroOneTree`, `HasZeroPath`, and `exampleTree₁`/`exampleTree₂` (`examples.tex:26-43`).
  - Naive `isinZero`/`pathZero` system and unsoundness (`examples.tex:53-67`).
  - Stratified-free `isin`/`pathZero` system, completeness, and soundness (`examples.tex:69-128`).
  - `DigitSeq`, `realVal`, `addRules`, `addCoaxioms`, concrete examples, completeness, soundness via
    approximated proof trees, and `c ∈ ℤ` unsoundness (`examples.tex:130-262`).
-/

public section

namespace Papers.arxiv_1808_02943

open Function Set

/-! ### Section 6.1: Mutual recursion on infinite `0`/`1` trees -/

section MutualRecursionTrees

/-- Concrete infinite `ℕ`-branching tree with node labels in `Fin 2` from **§6.1**
(`examples.tex:26-43`, distinct from the general trees of Definition 4.1). -/
@[ext]
structure ZeroOneTree : Type where
  ofNodeLabel ::
  /-- Label of the tree at finite branch path `α : List ℕ`. -/
  nodeLabel : List ℕ → Fin 2

namespace ZeroOneTree

/-- The root label of a `ZeroOneTree` (§6.1, `examples.tex:26-43`). -/
def root (t : ZeroOneTree) : Fin 2 :=
  t.nodeLabel []

/-- Definitional formula for `ZeroOneTree.root`. -/
theorem root_def (t : ZeroOneTree) : t.root = t.nodeLabel [] := by rfl

/-- The infinite stream of direct subtrees of a `ZeroOneTree` (§6.1, `examples.tex:26-43`). -/
def subtrees (t : ZeroOneTree) : Stream' ZeroOneTree :=
  fun n => ⟨fun α => t.nodeLabel (n :: α)⟩

/-- Definitional formula for `ZeroOneTree.subtrees`. -/
theorem subtrees_def (t : ZeroOneTree) (n : ℕ) (α : List ℕ) :
    (t.subtrees n).nodeLabel α = t.nodeLabel (n :: α) := by rfl

@[simp, grind =]
lemma nodeLabel_subtrees (t : ZeroOneTree) (n : ℕ) (α : List ℕ) :
    (t.subtrees n).nodeLabel α = t.nodeLabel (n :: α) := by rfl

/-- Construct a `ZeroOneTree` from a root label `r : Fin 2` and an infinite stream of direct
subtrees `sub : Stream' ZeroOneTree`. -/
def mk (r : Fin 2) (sub : Stream' ZeroOneTree) : ZeroOneTree where
  nodeLabel
    | [] => r
    | n :: α => (sub n).nodeLabel α

/-- Root label of `ZeroOneTree.mk r sub`. -/
@[simp, grind =]
theorem mk_root (r : Fin 2) (sub : Stream' ZeroOneTree) :
    (ZeroOneTree.mk r sub).root = r := by rfl

/-- Direct subtrees of `ZeroOneTree.mk r sub`. -/
@[simp, grind =]
theorem mk_subtrees (r : Fin 2) (sub : Stream' ZeroOneTree) :
    (ZeroOneTree.mk r sub).subtrees = sub := by rfl

/-- Eta rule for `ZeroOneTree`: reconstructing a tree from its root and direct subtrees yields the
original tree. -/
@[simp]
theorem eta (t : ZeroOneTree) : ZeroOneTree.mk t.root t.subtrees = t := by
  cases t
  ext α
  cases α <;> rfl

/-- Injectivity of `ZeroOneTree.mk`. -/
@[simp]
theorem mk_inj {r₁ r₂ : Fin 2} {sub₁ sub₂ : Stream' ZeroOneTree} :
    ZeroOneTree.mk r₁ sub₁ = ZeroOneTree.mk r₂ sub₂ ↔ r₁ = r₂ ∧ sub₁ = sub₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hr, hs⟩ => hr ▸ hs ▸ rfl⟩
  · simpa using congrArg ZeroOneTree.root h
  · simpa using congrArg ZeroOneTree.subtrees h

/-- A `ZeroOneTree` has an infinite all-zero path starting from its root when there is a branch
sequence `f : ℕ → ℕ` every finite prefix of which has label `0`. -/
def HasZeroPath (t : ZeroOneTree) : Prop :=
  ∃ f : ℕ → ℕ, ∀ n : ℕ, t.nodeLabel (List.ofFn fun i : Fin n => f i) = 0

/-- Definitional characterization of `ZeroOneTree.HasZeroPath`. -/
theorem hasZeroPath_def (t : ZeroOneTree) :
    t.HasZeroPath ↔
      ∃ f : ℕ → ℕ, ∀ n : ℕ, t.nodeLabel (List.ofFn fun i : Fin n => f i) = 0 := by rfl

/-- Sequence characterization of `ZeroOneTree.HasZeroPath` via consecutive direct subtrees. -/
theorem hasZeroPath_iff_exists_seq (t : ZeroOneTree) :
    t.HasZeroPath ↔
      ∃ p : ℕ → ZeroOneTree, p 0 = t ∧
        ∀ n : ℕ, (p n).root = 0 ∧ ∃ k : ℕ, p (n + 1) = (p n).subtrees k := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun n => ⟨fun α => t.nodeLabel (List.ofFn (fun i : Fin n => f i) ++ α)⟩,
      ?_, fun n => ⟨?_, f n, ?_⟩⟩
    · exact ZeroOneTree.ext (funext fun α => by simp)
    · simpa [root_def] using hf n
    · exact ZeroOneTree.ext (funext fun α => by
        simp only [nodeLabel_subtrees]
        rw [List.ofFn_succ', List.concat_eq_append, List.append_assoc, List.singleton_append]
        simp only [Fin.val_castSucc, Fin.val_last])
  · rintro ⟨p, hp0, hstep⟩
    let f : ℕ → ℕ := fun n => Classical.choose (hstep n).2
    have hf_eq (n : ℕ) : p (n + 1) = (p n).subtrees (f n) := Classical.choose_spec (hstep n).2
    have hlab : ∀ n : ℕ, ∀ α : List ℕ,
        (p n).nodeLabel α = t.nodeLabel (List.ofFn (fun i : Fin n => f i) ++ α) := by
      intro n
      induction n with
      | zero =>
        intro α
        simp [hp0]
      | succ n ih =>
        intro α
        rw [hf_eq n, nodeLabel_subtrees, ih (f n :: α), List.ofFn_succ', List.concat_eq_append,
          List.append_assoc, List.singleton_append]
    refine ⟨f, fun n => ?_⟩
    have hroot : (p n).root = 0 := (hstep n).1
    rw [root_def, hlab n [], List.append_nil] at hroot
    exact hroot

/-- Coinductive one-step unfolding of `ZeroOneTree.HasZeroPath`. -/
theorem hasZeroPath_iff (t : ZeroOneTree) :
    t.HasZeroPath ↔ t.root = 0 ∧ ∃ k : ℕ, (t.subtrees k).HasZeroPath := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨?_, f 0, fun n => f (n + 1), fun n => ?_⟩
    · simpa [root_def] using hf 0
    · rw [nodeLabel_subtrees]
      simpa [List.ofFn_succ] using hf (n + 1)
  · rintro ⟨hroot, k, f, hf⟩
    let g : ℕ → ℕ := Nat.rec k (fun n _ => f n)
    refine ⟨g, fun n => ?_⟩
    cases n with
    | zero => simpa [root_def] using hroot
    | succ n =>
      rw [List.ofFn_succ]
      simpa [g, nodeLabel_subtrees] using hf n

/-- A tree rooted at `0` with direct subtrees `l` has a zero path iff some subtree `l k` does. -/
theorem hasZeroPath_mk_zero (l : Stream' ZeroOneTree) :
    (ZeroOneTree.mk 0 l).HasZeroPath ↔ ∃ k : ℕ, (l k).HasZeroPath := by
  rw [hasZeroPath_iff]
  simp

/-- A tree rooted at `1` has no infinite all-zero path. -/
theorem not_hasZeroPath_mk_one (l : Stream' ZeroOneTree) :
    ¬ (ZeroOneTree.mk 1 l).HasZeroPath := by
  intro h
  have hroot : (ZeroOneTree.mk 1 l).root = 0 := (hasZeroPath_iff _).mp h |>.1
  simp at hroot

end ZeroOneTree

/-! #### Concrete mutually corecursive trees `t₁` and `t₂` -/

/-- State-machine label function defining the mutually corecursive trees `exampleTree₁` and
`exampleTree₂`. -/
def exampleTreeLabel : Fin 3 → List ℕ → Fin 2
  | 0, [] => 0
  | 0, n :: α => exampleTreeLabel (if n % 2 = 0 then 1 else 0) α
  | 1, [] => 0
  | 1, _ :: α => exampleTreeLabel 2 α
  | 2, [] => 1
  | 2, n :: α => exampleTreeLabel (if n % 2 = 0 then 1 else 0) α

/-- First concrete infinite `0`/`1` tree `t₁` defined by mutual corecursion. -/
def exampleTree₁ : ZeroOneTree :=
  ⟨exampleTreeLabel 0⟩

/-- Second concrete infinite `0`/`1` tree `t₂` defined by mutual corecursion. -/
def exampleTree₂ : ZeroOneTree :=
  ⟨exampleTreeLabel 1⟩

/-- Alternating infinite stream of direct subtrees `l₁ = t₂ :: t₁ :: l₁`. -/
def exampleList₁ : Stream' ZeroOneTree :=
  fun n => if n % 2 = 0 then exampleTree₂ else exampleTree₁

/-- Constant infinite stream of direct subtrees `l₂ = tree(1, l₁) :: l₂`. -/
def exampleList₂ : Stream' ZeroOneTree :=
  Stream'.const (ZeroOneTree.mk 1 exampleList₁)

/-- `exampleTree₁` satisfies the defining equation `t₁ = mk 0 l₁`. -/
theorem exampleTree₁_eq : exampleTree₁ = ZeroOneTree.mk 0 exampleList₁ := by
  refine ZeroOneTree.ext (funext fun α => ?_)
  cases α with
  | nil => rfl
  | cons n α =>
    change exampleTreeLabel (if n % 2 = 0 then 1 else 0) α = (exampleList₁ n).nodeLabel α
    dsimp [exampleList₁]
    split_ifs <;> rfl

/-- `exampleList₁` satisfies the defining equation `l₁ = t₂ :: t₁ :: l₁`. -/
theorem exampleList₁_eq :
    exampleList₁ = Stream'.cons exampleTree₂ (Stream'.cons exampleTree₁ exampleList₁) := by
  refine Stream'.ext fun n => ?_
  rcases n with _ | _ | n
  · rfl
  · rfl
  · change (if (n + 2) % 2 = 0 then exampleTree₂ else exampleTree₁) =
      (if n % 2 = 0 then exampleTree₂ else exampleTree₁)
    simp

/-- `exampleTree₂` satisfies the defining equation `t₂ = mk 0 l₂`. -/
theorem exampleTree₂_eq : exampleTree₂ = ZeroOneTree.mk 0 exampleList₂ := by
  refine ZeroOneTree.ext (funext fun α => ?_)
  cases α with
  | nil => rfl
  | cons _ α =>
    cases α with
    | nil => rfl
    | cons m β =>
      change exampleTreeLabel (if m % 2 = 0 then 1 else 0) β = (exampleList₁ m).nodeLabel β
      dsimp [exampleList₁]
      split_ifs <;> rfl

/-- `exampleList₂` satisfies the defining equation `l₂ = mk 1 l₁ :: l₂`. -/
theorem exampleList₂_eq :
    exampleList₂ = Stream'.cons (ZeroOneTree.mk 1 exampleList₁) exampleList₂ :=
  Stream'.const_eq (ZeroOneTree.mk 1 exampleList₁)

/-- `exampleTree₁` has an infinite all-zero path (taking branch `1` at every step). -/
theorem hasZeroPath_exampleTree₁ : exampleTree₁.HasZeroPath := by
  refine ⟨fun _ => 1, fun n => ?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change exampleTreeLabel 0 (1 :: List.ofFn fun _ : Fin n => (1 : ℕ)) = 0
    exact ih

/-- `exampleTree₂` has no infinite all-zero path. -/
theorem not_hasZeroPath_exampleTree₂ : ¬ exampleTree₂.HasZeroPath := by
  rw [exampleTree₂_eq, ZeroOneTree.hasZeroPath_mk_zero]
  rintro ⟨k, hk⟩
  exact ZeroOneTree.not_hasZeroPath_mk_one exampleList₁ hk

/-! #### Naive mutually recursive system and its unsoundness -/

/-- Judgements for the naive mutually recursive system on infinite `0`/`1` trees. -/
inductive ZeroPathNaiveJudgement : Type where
  | isinZero (l : Stream' ZeroOneTree)
  | pathZero (t : ZeroOneTree)

/-- Naive mutually recursive inference rules linking `isinZero` and `pathZero`. -/
def naiveZeroPathRules : InferenceSystem ZeroPathNaiveJudgement :=
  { ru : InferenceRule ZeroPathNaiveJudgement |
    (∃ l : Stream' ZeroOneTree,
      ru = ⟨{.isinZero l}, .pathZero (ZeroOneTree.mk 0 l)⟩) ∨
    (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
      ru = ⟨{.pathZero t}, .isinZero (Stream'.cons t l)⟩) ∨
    (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
      ru = ⟨{.isinZero l}, .isinZero (Stream'.cons t l)⟩) }

/-- Definitional characterization of `naiveZeroPathRules`. -/
theorem naiveZeroPathRules_def :
    naiveZeroPathRules =
      { ru : InferenceRule ZeroPathNaiveJudgement |
        (∃ l : Stream' ZeroOneTree,
          ru = ⟨{.isinZero l}, .pathZero (ZeroOneTree.mk 0 l)⟩) ∨
        (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
          ru = ⟨{.pathZero t}, .isinZero (Stream'.cons t l)⟩) ∨
        (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
          ru = ⟨{.isinZero l}, .isinZero (Stream'.cons t l)⟩) } := by rfl

/-- Coaxioms for the naive system: every judgement of shape `pathZero t` is a coaxiom. -/
def naiveZeroPathCoaxioms : Set ZeroPathNaiveJudgement :=
  { j : ZeroPathNaiveJudgement | ∃ t : ZeroOneTree, j = .pathZero t }

/-- Definitional characterization of `naiveZeroPathCoaxioms`. -/
theorem naiveZeroPathCoaxioms_def :
    naiveZeroPathCoaxioms =
      { j : ZeroPathNaiveJudgement | ∃ t : ZeroOneTree, j = .pathZero t } := by rfl

private def naiveZeroPathWitnessSet : Set ZeroPathNaiveJudgement :=
  { j : ZeroPathNaiveJudgement |
    (∃ l : Stream' ZeroOneTree, j = .isinZero l) ∨
    (∃ l : Stream' ZeroOneTree, j = .pathZero (ZeroOneTree.mk 0 l)) }

private theorem isConsistent_naiveZeroPathWitnessSet :
    naiveZeroPathRules.IsConsistent naiveZeroPathWitnessSet := by
  rintro j (⟨l, rfl⟩ | ⟨l, rfl⟩)
  · refine ⟨⟨{.isinZero l.tail}, .isinZero (Stream'.cons l.head l.tail)⟩, ?_, ?_, ?_⟩
    · exact Or.inr (Or.inr ⟨l.head, l.tail, rfl⟩)
    · intro x hx
      simp only [Set.mem_singleton_iff] at hx
      subst hx
      exact Or.inl ⟨l.tail, rfl⟩
    · simp
  · refine ⟨⟨{.isinZero l}, .pathZero (ZeroOneTree.mk 0 l)⟩, Or.inl ⟨l, rfl⟩, ?_, rfl⟩
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact Or.inl ⟨l, rfl⟩

private theorem naiveZeroPathWitnessSet_subset_ind_extendWith :
    naiveZeroPathWitnessSet ⊆
      (naiveZeroPathRules.extendWith naiveZeroPathCoaxioms).ind := by
  rintro j (⟨l, rfl⟩ | ⟨l, rfl⟩)
  · have hcoax : ZeroPathNaiveJudgement.pathZero l.head ∈
        (naiveZeroPathRules.extendWith naiveZeroPathCoaxioms).ind := by
      refine InferenceSystem.isClosed_ind _ ⟨InferenceRule.axiom (.pathZero l.head), ?_, ?_, rfl⟩
      · exact InferenceSystem.axiom_mem_extendWith ⟨l.head, rfl⟩
      · exact Set.empty_subset _
    have hrule :
        ⟨{.pathZero l.head}, .isinZero (Stream'.cons l.head l.tail)⟩ ∈
          naiveZeroPathRules.extendWith naiveZeroPathCoaxioms :=
      InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inl ⟨l.head, l.tail, rfl⟩))
    have hmem : ZeroPathNaiveJudgement.isinZero (Stream'.cons l.head l.tail) ∈
        (naiveZeroPathRules.extendWith naiveZeroPathCoaxioms).ind := by
      refine InferenceSystem.isClosed_ind _ ⟨_, hrule, ?_, rfl⟩
      intro x hx
      simp only [Set.mem_singleton_iff] at hx
      exact hx ▸ hcoax
    simpa using hmem
  · refine InferenceSystem.isClosed_ind _
      ⟨InferenceRule.axiom (.pathZero (ZeroOneTree.mk 0 l)), ?_, Set.empty_subset _, rfl⟩
    exact InferenceSystem.axiom_mem_extendWith ⟨ZeroOneTree.mk 0 l, rfl⟩

/-- Unsoundness of the naive system: `isinZero l` is derivable for every infinite stream `l` of
`0`/`1` trees. -/
theorem mem_gen_naiveZeroPath_isinZero (l : Stream' ZeroOneTree) :
    ZeroPathNaiveJudgement.isinZero l ∈
      InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms :=
  InferenceSystem.bounded_coinduction isConsistent_naiveZeroPathWitnessSet
    naiveZeroPathWitnessSet_subset_ind_extendWith (Or.inl ⟨l, rfl⟩)

/-- Every `0`-rooted tree satisfies `pathZero t` in the naive system. -/
theorem mem_gen_naiveZeroPath_pathZero_of_root_eq_zero {t : ZeroOneTree} (ht : t.root = 0) :
    ZeroPathNaiveJudgement.pathZero t ∈
      InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms := by
  have hmem : ZeroPathNaiveJudgement.pathZero (ZeroOneTree.mk 0 t.subtrees) ∈
      InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms :=
    InferenceSystem.bounded_coinduction isConsistent_naiveZeroPathWitnessSet
      naiveZeroPathWitnessSet_subset_ind_extendWith (Or.inr ⟨t.subtrees, rfl⟩)
  rwa [← ht, ZeroOneTree.eta] at hmem

/-- Exact characterization of `pathZero t` in the naive system: it holds iff `t.root = 0`. -/
theorem mem_gen_naiveZeroPath_pathZero_iff (t : ZeroOneTree) :
    ZeroPathNaiveJudgement.pathZero t ∈
      InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms ↔ t.root = 0 := by
  constructor
  · intro ht
    have hcons : ZeroPathNaiveJudgement.pathZero t ∈
        naiveZeroPathRules.op (InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms) :=
      InferenceSystem.isConsistent_gen naiveZeroPathRules naiveZeroPathCoaxioms ht
    rcases hcons with ⟨ru, hru, _, hconc⟩
    rcases hru with ⟨l, rfl⟩ | ⟨t', l, rfl⟩ | ⟨t', l, rfl⟩
    · simp only [ZeroPathNaiveJudgement.pathZero.injEq] at hconc
      rw [← hconc, ZeroOneTree.mk_root]
    · simp at hconc
    · simp at hconc
  · exact mem_gen_naiveZeroPath_pathZero_of_root_eq_zero

/-- In the naive system, `pathZero exampleTree₂` is derivable even though `exampleTree₂` has no
infinite all-zero path. -/
theorem exampleTree₂_mem_gen_naiveZeroPath :
    ZeroPathNaiveJudgement.pathZero exampleTree₂ ∈
      InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms :=
  mem_gen_naiveZeroPath_pathZero_of_root_eq_zero rfl

/-- Unsoundness witness for the naive mutually recursive system. -/
theorem naiveZeroPath_unsound :
    ∃ t : ZeroOneTree,
      ZeroPathNaiveJudgement.pathZero t ∈
        InferenceSystem.gen naiveZeroPathRules naiveZeroPathCoaxioms ∧ ¬ t.HasZeroPath :=
  ⟨exampleTree₂, exampleTree₂_mem_gen_naiveZeroPath, not_hasZeroPath_exampleTree₂⟩

/-! #### Repaired stratified-free `isin`/`pathZero` system -/

/-- Judgements for the repaired stratified-free inference system on infinite `0`/`1` trees. -/
inductive ZeroPathJudgement : Type where
  | isin (t : ZeroOneTree) (l : Stream' ZeroOneTree)
  | pathZero (t : ZeroOneTree)

/-- Stratified-free inference rules decoupling `isin` from `pathZero`. -/
def zeroPathRules : InferenceSystem ZeroPathJudgement :=
  { ru : InferenceRule ZeroPathJudgement |
    (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
      ru = ⟨{.isin t l, .pathZero t}, .pathZero (ZeroOneTree.mk 0 l)⟩) ∨
    (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
      ru = InferenceRule.axiom (.isin t (Stream'.cons t l))) ∨
    (∃ (t t' : ZeroOneTree) (l : Stream' ZeroOneTree),
      ru = ⟨{.isin t l}, .isin t (Stream'.cons t' l)⟩) }

/-- Definitional characterization of `zeroPathRules`. -/
theorem zeroPathRules_def :
    zeroPathRules =
      { ru : InferenceRule ZeroPathJudgement |
        (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
          ru = ⟨{.isin t l, .pathZero t}, .pathZero (ZeroOneTree.mk 0 l)⟩) ∨
        (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
          ru = InferenceRule.axiom (.isin t (Stream'.cons t l))) ∨
        (∃ (t t' : ZeroOneTree) (l : Stream' ZeroOneTree),
          ru = ⟨{.isin t l}, .isin t (Stream'.cons t' l)⟩) } := by rfl

/-- Coaxioms for the stratified-free system: every judgement of shape `pathZero t` is a coaxiom. -/
def zeroPathCoaxioms : Set ZeroPathJudgement :=
  { j : ZeroPathJudgement | ∃ t : ZeroOneTree, j = .pathZero t }

/-- Definitional characterization of `zeroPathCoaxioms`. -/
theorem zeroPathCoaxioms_def :
    zeroPathCoaxioms =
      { j : ZeroPathJudgement | ∃ t : ZeroOneTree, j = .pathZero t } := by rfl

/-- Intended specification of `zeroPathRules` with `zeroPathCoaxioms`. -/
def zeroPathSpec : Set ZeroPathJudgement :=
  { j : ZeroPathJudgement |
    (∃ t : ZeroOneTree, j = .pathZero t ∧ t.HasZeroPath) ∨
    (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree), j = .isin t l ∧ ∃ k : ℕ, l k = t) }

/-- Definitional characterization of `zeroPathSpec`. -/
theorem zeroPathSpec_def :
    zeroPathSpec =
      { j : ZeroPathJudgement |
        (∃ t : ZeroOneTree, j = .pathZero t ∧ t.HasZeroPath) ∨
        (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree),
          j = .isin t l ∧ ∃ k : ℕ, l k = t) } := by rfl

/-- `zeroPathSpec` is consistent with respect to `zeroPathRules`. -/
theorem isConsistent_zeroPathSpec : zeroPathRules.IsConsistent zeroPathSpec := by
  rintro j (⟨t, rfl, ht⟩ | ⟨t, l, rfl, k, hk⟩)
  · obtain ⟨hroot, k, hsub⟩ := (ZeroOneTree.hasZeroPath_iff t).mp ht
    let l : Stream' ZeroOneTree := t.subtrees
    let t' : ZeroOneTree := l k
    refine ⟨⟨{.isin t' l, .pathZero t'}, .pathZero (ZeroOneTree.mk 0 l)⟩,
      Or.inl ⟨t', l, rfl⟩, ?_, ?_⟩
    · intro x hx
      rcases hx with rfl | rfl
      · exact Or.inr ⟨t', l, rfl, k, rfl⟩
      · exact Or.inl ⟨t', rfl, hsub⟩
    · change ZeroPathJudgement.pathZero (ZeroOneTree.mk 0 t.subtrees) = .pathZero t
      rw [← hroot, ZeroOneTree.eta]
  · cases k with
    | zero =>
      have hhead : l.head = t := hk
      refine ⟨InferenceRule.axiom (.isin t (Stream'.cons t l.tail)),
        Or.inr (Or.inl ⟨t, l.tail, rfl⟩), Set.empty_subset _, ?_⟩
      change ZeroPathJudgement.isin t (Stream'.cons t l.tail) = .isin t l
      rw [← hhead, Stream'.eta]
    | succ k =>
      have htail : l.tail k = t := hk
      refine ⟨⟨{.isin t l.tail}, .isin t (Stream'.cons l.head l.tail)⟩,
        Or.inr (Or.inr ⟨t, l.head, l.tail, rfl⟩), ?_, ?_⟩
      · intro x hx
        simp only [Set.mem_singleton_iff] at hx
        subst hx
        exact Or.inr ⟨t, l.tail, rfl, k, htail⟩
      · simp

/-- Every element of `zeroPathSpec` belongs to `ind (zeroPathRules.extendWith zeroPathCoaxioms)`. -/
theorem zeroPathSpec_subset_ind_extendWith :
    zeroPathSpec ⊆ (zeroPathRules.extendWith zeroPathCoaxioms).ind := by
  rintro j (⟨t, rfl, _⟩ | ⟨t, l, rfl, k, hk⟩)
  · refine InferenceSystem.isClosed_ind _
      ⟨InferenceRule.axiom (.pathZero t), InferenceSystem.axiom_mem_extendWith ⟨t, rfl⟩,
        Set.empty_subset _, rfl⟩
  · induction k generalizing l with
    | zero =>
      have hhead : l.head = t := hk
      have hax : InferenceRule.axiom (.isin t (Stream'.cons t l.tail)) ∈
          zeroPathRules.extendWith zeroPathCoaxioms :=
        InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inl ⟨t, l.tail, rfl⟩))
      have hmem : ZeroPathJudgement.isin t (Stream'.cons t l.tail) ∈
          (zeroPathRules.extendWith zeroPathCoaxioms).ind :=
        InferenceSystem.isClosed_ind _ ⟨_, hax, Set.empty_subset _, rfl⟩
      simpa [← hhead, Stream'.eta] using hmem
    | succ k ih =>
      have htail : ZeroPathJudgement.isin t l.tail ∈
          (zeroPathRules.extendWith zeroPathCoaxioms).ind := ih l.tail hk
      have hrule : ⟨{.isin t l.tail}, .isin t (Stream'.cons l.head l.tail)⟩ ∈
          zeroPathRules.extendWith zeroPathCoaxioms :=
        InferenceSystem.subset_extendWith _ _ (Or.inr (Or.inr ⟨t, l.head, l.tail, rfl⟩))
      have hmem : ZeroPathJudgement.isin t (Stream'.cons l.head l.tail) ∈
          (zeroPathRules.extendWith zeroPathCoaxioms).ind := by
        refine InferenceSystem.isClosed_ind _ ⟨_, hrule, ?_, rfl⟩
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        exact hx ▸ htail
      simpa using hmem

/-- Completeness of the stratified-free system via bounded coinduction. -/
theorem zeroPathSpec_subset_gen :
    zeroPathSpec ⊆ InferenceSystem.gen zeroPathRules zeroPathCoaxioms :=
  InferenceSystem.bounded_coinduction isConsistent_zeroPathSpec zeroPathSpec_subset_ind_extendWith

/-- Inductive characterization of `isin` in the coaxiom closure of `zeroPathRules`:
`isin t l ∈ ind (extendWith zeroPathRules zeroPathCoaxioms)` iff `l k = t` for some `k`. -/
theorem mem_ind_extendWith_zeroPath_isin_iff (t : ZeroOneTree) (l : Stream' ZeroOneTree) :
    ZeroPathJudgement.isin t l ∈ (zeroPathRules.extendWith zeroPathCoaxioms).ind ↔
      ∃ k : ℕ, l k = t := by
  constructor
  · intro h
    let S : Set ZeroPathJudgement :=
      { j : ZeroPathJudgement |
        (∃ (t : ZeroOneTree) (l : Stream' ZeroOneTree), j = .isin t l ∧ ∃ k : ℕ, l k = t) ∨
        (∃ t : ZeroOneTree, j = .pathZero t) }
    have hclosed : (zeroPathRules.extendWith zeroPathCoaxioms).IsClosed S := by
      rw [InferenceSystem.isClosed_iff_forall]
      rintro ru (hru | ⟨_, ⟨t', rfl⟩, rfl⟩) hprem
      · rcases hru with ⟨t', l', rfl⟩ | ⟨t', l', rfl⟩ | ⟨t', t'', l', rfl⟩
        · exact Or.inr ⟨ZeroOneTree.mk 0 l', rfl⟩
        · exact Or.inl ⟨t', Stream'.cons t' l', rfl, 0, rfl⟩
        · have hmem : ZeroPathJudgement.isin t' l' ∈ S := hprem (Set.mem_singleton _)
          rcases hmem with ⟨t₁, l₁, heq, k, hk⟩ | ⟨t₁, heq⟩
          · simp only [ZeroPathJudgement.isin.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact Or.inl ⟨t', Stream'.cons t'' l', rfl, k + 1, hk⟩
          · simp at heq
      · exact Or.inr ⟨t', rfl⟩
    rcases InferenceSystem.ind_principle hclosed h with ⟨t', l', heq, k, hk⟩ | ⟨t', heq⟩
    · simp only [ZeroPathJudgement.isin.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨k, hk⟩
    · simp at heq
  · rintro ⟨k, hk⟩
    exact zeroPathSpec_subset_ind_extendWith (Or.inr ⟨t, l, rfl, k, hk⟩)

/-- Soundness of the stratified-free system: every generated judgement belongs to `zeroPathSpec`. -/
theorem gen_zeroPath_subset_spec :
    InferenceSystem.gen zeroPathRules zeroPathCoaxioms ⊆ zeroPathSpec := by
  intro j hj
  cases j with
  | isin t l =>
    have hind : ZeroPathJudgement.isin t l ∈ (zeroPathRules.extendWith zeroPathCoaxioms).ind :=
      InferenceSystem.gen_subset_ind_extendWith _ _ hj
    exact Or.inr ⟨t, l, rfl, (mem_ind_extendWith_zeroPath_isin_iff t l).mp hind⟩
  | pathZero t =>
    refine Or.inl ⟨t, rfl, (ZeroOneTree.hasZeroPath_iff_exists_seq t).mpr ?_⟩
    have hstep : ∀ s : ZeroOneTree,
        ZeroPathJudgement.pathZero s ∈ InferenceSystem.gen zeroPathRules zeroPathCoaxioms →
          s.root = 0 ∧ ∃ k : ℕ,
            ZeroPathJudgement.pathZero (s.subtrees k) ∈
              InferenceSystem.gen zeroPathRules zeroPathCoaxioms := by
      intro s hs
      have hcons := InferenceSystem.isConsistent_gen zeroPathRules zeroPathCoaxioms hs
      rcases hcons with ⟨ru, hru, hprem, hconc⟩
      rcases hru with ⟨t', l, rfl⟩ | ⟨t', l, rfl⟩ | ⟨t', t'', l, rfl⟩
      · simp only [ZeroPathJudgement.pathZero.injEq] at hconc
        have hisin_mem : ZeroPathJudgement.isin t' l ∈
            InferenceSystem.gen zeroPathRules zeroPathCoaxioms := hprem (Set.mem_insert _ _)
        have hpath_mem : ZeroPathJudgement.pathZero t' ∈
            InferenceSystem.gen zeroPathRules zeroPathCoaxioms :=
          hprem (Set.mem_insert_of_mem _ (Set.mem_singleton _))
        have hind : ZeroPathJudgement.isin t' l ∈ (zeroPathRules.extendWith zeroPathCoaxioms).ind :=
          InferenceSystem.gen_subset_ind_extendWith _ _ hisin_mem
        obtain ⟨k, hk⟩ := (mem_ind_extendWith_zeroPath_isin_iff t' l).mp hind
        refine ⟨by rw [← hconc, ZeroOneTree.mk_root], k, ?_⟩
        rw [← hconc, ZeroOneTree.mk_subtrees, hk]
        exact hpath_mem
      · simp at hconc
      · simp at hconc
    classical
    let Node := { s : ZeroOneTree //
      ZeroPathJudgement.pathZero s ∈ InferenceSystem.gen zeroPathRules zeroPathCoaxioms }
    let next (u : Node) : Node :=
      let k := Classical.choose (hstep u.1 u.2).2
      ⟨u.1.subtrees k, Classical.choose_spec (hstep u.1 u.2).2⟩
    let seq : ℕ → Node := Nat.rec ⟨t, hj⟩ fun _ u => next u
    refine ⟨fun n => (seq n).1, rfl, fun n => ⟨(hstep (seq n).1 (seq n).2).1, ?_⟩⟩
    exact ⟨Classical.choose (hstep (seq n).1 (seq n).2).2, rfl⟩

/-- Exact characterization of `gen zeroPathRules zeroPathCoaxioms`. -/
theorem mem_gen_zeroPath_iff (j : ZeroPathJudgement) :
    j ∈ InferenceSystem.gen zeroPathRules zeroPathCoaxioms ↔ j ∈ zeroPathSpec :=
  ⟨fun hj => gen_zeroPath_subset_spec hj, fun hj => zeroPathSpec_subset_gen hj⟩

/-- `pathZero t` is generated in the stratified-free system iff `t` has an infinite all-zero
path. -/
theorem mem_gen_zeroPath_pathZero_iff (t : ZeroOneTree) :
    ZeroPathJudgement.pathZero t ∈ InferenceSystem.gen zeroPathRules zeroPathCoaxioms ↔
      t.HasZeroPath := by
  cases t
  rw [mem_gen_zeroPath_iff, zeroPathSpec_def]
  simp

/-- `isin t l` is generated in the stratified-free system iff `t` appears in `l`. -/
theorem mem_gen_zeroPath_isin_iff (t : ZeroOneTree) (l : Stream' ZeroOneTree) :
    ZeroPathJudgement.isin t l ∈ InferenceSystem.gen zeroPathRules zeroPathCoaxioms ↔
      ∃ k : ℕ, l k = t := by
  cases t
  rw [mem_gen_zeroPath_iff, zeroPathSpec_def]
  simp [eq_comm]

/-- `exampleTree₁` satisfies `pathZero` in the stratified-free system. -/
theorem exampleTree₁_mem_gen_zeroPath :
    ZeroPathJudgement.pathZero exampleTree₁ ∈
      InferenceSystem.gen zeroPathRules zeroPathCoaxioms :=
  (mem_gen_zeroPath_pathZero_iff exampleTree₁).mpr hasZeroPath_exampleTree₁

/-- `exampleTree₂` does not satisfy `pathZero` in the stratified-free system. -/
theorem exampleTree₂_notMem_gen_zeroPath :
    ZeroPathJudgement.pathZero exampleTree₂ ∉
      InferenceSystem.gen zeroPathRules zeroPathCoaxioms := by
  rw [mem_gen_zeroPath_pathZero_iff]
  exact not_hasZeroPath_exampleTree₂

end MutualRecursionTrees

/-! ### Section 6.2: Real-number addition in `[0, 1]` -/

section RealAddition

/-- Infinite sequence of decimal digits representing a real number in `[0, 1]`. -/
abbrev DigitSeq := Stream' (Fin 10)

/-- The real number in `[0, 1]` represented by a decimal digit sequence `r`. -/
noncomputable def realVal (r : DigitSeq) : ℝ :=
  ∑' i : ℕ, (10 : ℝ) ^ (-(i + 1 : ℤ)) * ((r i : ℕ) : ℝ)

/-- Definitional formula for `realVal`. -/
theorem realVal_def (r : DigitSeq) :
    realVal r = ∑' i : ℕ, (10 : ℝ) ^ (-(i + 1 : ℤ)) * ((r i : ℕ) : ℝ) := by rfl

private lemma zpow_neg_nat_add_one (i : ℕ) :
    (10 : ℝ) ^ (-(i + 1 : ℤ)) = (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i := by
  have h1 : -(i + 1 : ℤ) = -(((i + 1 : ℕ) : ℤ)) := by simp
  rw [h1, zpow_neg, zpow_natCast, ← inv_pow, pow_succ']

private lemma tsum_nine_tenths_geometric :
    (∑' i : ℕ, (9 : ℝ) * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i) = 1 := by
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

/-- The decimal expansion series defining `realVal r` is summable for every `r : DigitSeq`. -/
theorem summable_realVal (r : DigitSeq) :
    Summable fun i : ℕ => (10 : ℝ) ^ (-(i + 1 : ℤ)) * ((r i : ℕ) : ℝ) := by
  have hdom : Summable fun i : ℕ => (9 : ℝ) * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) (fun i => ?_) hdom
  rw [zpow_neg_nat_add_one]
  have hd : ((r i : ℕ) : ℝ) ≤ 9 := by
    exact_mod_cast Nat.le_of_lt_succ (r i).isLt
  calc
    (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i * ((r i : ℕ) : ℝ)
        ≤ (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i * 9 := by gcongr
    _ = (9 : ℝ) * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i := by ring

/-- Every digit sequence represents a nonnegative real number. -/
theorem realVal_nonneg (r : DigitSeq) : 0 ≤ realVal r :=
  tsum_nonneg fun _ => mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)

/-- Every digit sequence represents a real number at most `1`. -/
theorem realVal_le_one (r : DigitSeq) : realVal r ≤ 1 := by
  have hdom : Summable fun i : ℕ => (9 : ℝ) * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
  calc
    realVal r ≤ ∑' i : ℕ, (9 : ℝ) * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i := by
      refine (summable_realVal r).tsum_le_tsum (fun i => ?_) hdom
      rw [zpow_neg_nat_add_one]
      have hd : ((r i : ℕ) : ℝ) ≤ 9 := by
        exact_mod_cast Nat.le_of_lt_succ (r i).isLt
      calc
        (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i * ((r i : ℕ) : ℝ)
            ≤ (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i * 9 := by gcongr
        _ = (9 : ℝ) * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i := by ring
    _ = 1 := tsum_nine_tenths_geometric

/-- Shift identity for decimal digit sequences: `realVal (d :: r) = 10⁻¹ * (d + realVal r)`. -/
theorem realVal_cons (d : Fin 10) (r : DigitSeq) :
    realVal (Stream'.cons d r) = (10 : ℝ)⁻¹ * (((d : ℕ) : ℝ) + realVal r) := by
  rw [realVal_def, (summable_realVal (Stream'.cons d r)).tsum_eq_zero_add]
  have h0 : (10 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)) * (((Stream'.cons d r).get 0 : ℕ) : ℝ) =
      (10 : ℝ)⁻¹ * ((d : ℕ) : ℝ) := by
    rw [Stream'.get_zero_cons]
    norm_num
  have htail :
      (∑' i : ℕ, (10 : ℝ) ^ (-(((i + 1 : ℕ) : ℤ) + 1)) *
        (((Stream'.cons d r).get (i + 1) : ℕ) : ℝ)) = (10 : ℝ)⁻¹ * realVal r := by
    rw [realVal_def, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [Stream'.get_succ_cons]
    change (10 : ℝ) ^ (-((i + 1 : ℕ) + 1 : ℤ)) * ((r i : ℕ) : ℝ) =
      (10 : ℝ)⁻¹ * ((10 : ℝ) ^ (-(i + 1 : ℤ)) * ((r i : ℕ) : ℝ))
    rw [zpow_neg_nat_add_one (i + 1), zpow_neg_nat_add_one i, pow_succ']
    ring
  change (10 : ℝ) ^ (-(((0 : ℕ) : ℤ) + 1)) * (((Stream'.cons d r).get 0 : ℕ) : ℝ) +
      (∑' i : ℕ, (10 : ℝ) ^ (-(((i + 1 : ℕ) : ℤ) + 1)) *
        (((Stream'.cons d r).get (i + 1) : ℕ) : ℝ)) =
    (10 : ℝ)⁻¹ * (((d : ℕ) : ℝ) + realVal r)
  rw [h0, htail, mul_add]

/-- The all-zero digit sequence represents `0`. -/
@[simp]
theorem realVal_const_zero : realVal (Stream'.const 0) = 0 := by
  change ∑' i : ℕ, (10 : ℝ) ^ (-(i + 1 : ℤ)) * (((Stream'.const (0 : Fin 10)).get i : ℕ) : ℝ) =
    0
  simp

/-- The all-nine digit sequence represents `1`. -/
theorem realVal_const_nine : realVal (Stream'.const (9 : Fin 10)) = 1 := by
  rw [realVal_def, ← tsum_nine_tenths_geometric]
  refine tsum_congr fun i => ?_
  rw [zpow_neg_nat_add_one]
  have h9 : (((Stream'.const (9 : Fin 10)).get i : ℕ) : ℝ) = 9 := by
    rw [Stream'.get_const]
    norm_num [Fin.val_ofNat]
  change (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i * (((Stream'.const (9 : Fin 10)).get i : ℕ) : ℝ) =
    9 * (10 : ℝ)⁻¹ * (10 : ℝ)⁻¹ ^ i
  rw [h9]
  ring

/-- Judgement `add(r₁, r₂, r, c)` for real-number addition with carry in `[0, 1]`. -/
@[ext]
structure AddJudgement : Type where
  /-- First summand digit sequence `r₁`. -/
  lhs : DigitSeq
  /-- Second summand digit sequence `r₂`. -/
  rhs : DigitSeq
  /-- Result digit sequence `r`. -/
  sum : DigitSeq
  /-- Integer carry `c`. -/
  carry : ℤ

/-- Valid carries `{-1, 0, 1, 2}` for complete addition in `[0, 1]`. -/
def addValidCarries : Set ℤ :=
  {-1, 0, 1, 2}

/-- Definitional formula for `addValidCarries`. -/
theorem addValidCarries_def : addValidCarries = ({-1, 0, 1, 2} : Set ℤ) := by rfl

/-- Inference system for decimal digit-stream addition with carries. -/
def addRules : InferenceSystem AddJudgement :=
  { ru : InferenceRule AddJudgement |
    ∃ (r₁ r₂ r : DigitSeq) (d₁ d₂ : Fin 10) (c : ℤ),
      let s : ℤ := ((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c
      ru =
        ⟨{⟨r₁, r₂, r, c⟩},
          ⟨Stream'.cons d₁ r₁, Stream'.cons d₂ r₂,
            Stream'.cons ⟨(s % 10).toNat, by omega⟩ r, s / 10⟩⟩ }

/-- Definitional characterization of `addRules`. -/
theorem addRules_def :
    addRules =
      { ru : InferenceRule AddJudgement |
        ∃ (r₁ r₂ r : DigitSeq) (d₁ d₂ : Fin 10) (c : ℤ),
          let s : ℤ := ((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c
          ru =
            ⟨{⟨r₁, r₂, r, c⟩},
              ⟨Stream'.cons d₁ r₁, Stream'.cons d₂ r₂,
                Stream'.cons ⟨(s % 10).toNat, by omega⟩ r, s / 10⟩⟩ } := by rfl

/-- Coaxioms for `addRules`: judgements whose carry lies in `{-1, 0, 1, 2}`. -/
def addCoaxioms : Set AddJudgement :=
  { j : AddJudgement | j.carry ∈ addValidCarries }

/-- Definitional characterization of `addCoaxioms`. -/
theorem addCoaxioms_def :
    addCoaxioms = { j : AddJudgement | j.carry ∈ addValidCarries } := by rfl

/-- `addCoaxioms` is closed under `addRules.extendWith addCoaxioms`. -/
theorem isClosed_addCoaxioms_extendWith :
    (addRules.extendWith addCoaxioms).IsClosed addCoaxioms := by
  rw [InferenceSystem.isClosed_iff_forall]
  rintro ru (hru | ⟨j, hj, rfl⟩) hprem
  · rcases hru with ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩
    have hc : c ∈ addValidCarries := hprem (Set.mem_singleton _)
    have hd₁ : (d₁ : ℕ) < 10 := d₁.isLt
    have hd₂ : (d₂ : ℕ) < 10 := d₂.isLt
    simp only [addCoaxioms_def, Set.mem_ofPred_eq, addValidCarries_def, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hc ⊢
    omega
  · exact hj

/-- The inductive closure of `addRules` with `addCoaxioms` equals `addCoaxioms`. -/
theorem ind_extendWith_addRules_eq :
    (addRules.extendWith addCoaxioms).ind = addCoaxioms := by
  refine le_antisymm (InferenceSystem.ind_principle isClosed_addCoaxioms_extendWith) ?_
  intro j hj
  exact InferenceSystem.isClosed_ind _
    ⟨InferenceRule.axiom j, InferenceSystem.axiom_mem_extendWith hj, Set.empty_subset _, rfl⟩

/-- Every judgement `j'` is the conclusion of at most one rule in `addRules`. -/
theorem addRules_finite_conclusion (j' : AddJudgement) :
    { ru ∈ addRules | ru.conclusion = j' }.Finite := by
  refine Set.Subsingleton.finite ?_
  rintro ru₁ ⟨⟨r₁, r₂, r, d₁, d₂, c, rfl⟩, h₁⟩ ru₂ ⟨⟨r₁', r₂', r', d₁', d₂', c', rfl⟩, h₂⟩
  have hconc : AddJudgement.mk (Stream'.cons d₁ r₁) (Stream'.cons d₂ r₂)
      (Stream'.cons ⟨((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) % 10).toNat, by omega⟩ r)
      ((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) / 10) =
    AddJudgement.mk (Stream'.cons d₁' r₁') (Stream'.cons d₂' r₂')
      (Stream'.cons ⟨((((d₁' : ℕ) : ℤ) + ((d₂' : ℕ) : ℤ) + c') % 10).toNat, by omega⟩ r')
      ((((d₁' : ℕ) : ℤ) + ((d₂' : ℕ) : ℤ) + c') / 10) := h₁.trans h₂.symm
  obtain ⟨hlhs, hrhs, hsum, hcarry⟩ := AddJudgement.mk.inj hconc
  obtain ⟨rfl, rfl⟩ := Stream'.cons_injective2 hlhs
  obtain ⟨rfl, rfl⟩ := Stream'.cons_injective2 hrhs
  obtain ⟨hd, rfl⟩ := Stream'.cons_injective2 hsum
  have hd_val : ((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) % 10) =
      ((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c') % 10) := by
    have := congrArg Fin.val hd
    dsimp only at this
    omega
  have hc_eq : c = c' := by omega
  subst hc_eq
  rfl

/-- Intended semantic specification for real-number addition in `[0, 1]`. -/
def addSpec : Set AddJudgement :=
  { j : AddJudgement |
    j.carry ∈ addValidCarries ∧
      realVal j.lhs + realVal j.rhs = realVal j.sum + (j.carry : ℝ) }

/-- Definitional characterization of `addSpec`. -/
theorem addSpec_def :
    addSpec =
      { j : AddJudgement |
        j.carry ∈ addValidCarries ∧
          realVal j.lhs + realVal j.rhs = realVal j.sum + (j.carry : ℝ) } := by rfl

/-- Any valid real-addition equation `⟦r₁⟧ + ⟦r₂⟧ = ⟦r⟧ + c` forces `c ∈ {-1, 0, 1, 2}`. -/
theorem carry_mem_addValidCarries_of_realVal_eq {r₁ r₂ r : DigitSeq} {c : ℤ}
    (heq : realVal r₁ + realVal r₂ = realVal r + (c : ℝ)) : c ∈ addValidCarries := by
  have h10 := realVal_nonneg r₁
  have h11 := realVal_le_one r₁
  have h20 := realVal_nonneg r₂
  have h21 := realVal_le_one r₂
  have h30 := realVal_nonneg r
  have h31 := realVal_le_one r
  have hlo : (-1 : ℝ) ≤ (c : ℝ) := by linarith
  have hhi : (c : ℝ) ≤ 2 := by linarith
  have hloZ : (-1 : ℤ) ≤ c := by exact_mod_cast hlo
  have hhiZ : c ≤ 2 := by exact_mod_cast hhi
  simp only [addValidCarries_def, Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- `addSpec` is consistent with respect to `addRules`. -/
theorem isConsistent_addSpec : addRules.IsConsistent addSpec := by
  rintro ⟨r₁', r₂', r', c'⟩ ⟨hc', heq'⟩
  let d₁ : Fin 10 := r₁'.head
  let d₂ : Fin 10 := r₂'.head
  let d : Fin 10 := r'.head
  let r₁ : DigitSeq := r₁'.tail
  let r₂ : DigitSeq := r₂'.tail
  let r : DigitSeq := r'.tail
  let c : ℤ := 10 * c' + ((d : ℕ) : ℤ) - ((d₁ : ℕ) : ℤ) - ((d₂ : ℕ) : ℤ)
  have hd : (d : ℕ) < 10 := d.isLt
  have hs_mod : (((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) % 10 = ((d : ℕ) : ℤ) := by
    dsimp [c]
    omega
  have hs_div : (((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) / 10 = c' := by
    dsimp [c]
    omega
  have hd_fin : (⟨((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) % 10).toNat, by omega⟩ : Fin 10) = d := by
    ext
    dsimp only
    omega
  have hr₁' : Stream'.cons d₁ r₁ = r₁' := Stream'.eta r₁'
  have hr₂' : Stream'.cons d₂ r₂ = r₂' := Stream'.eta r₂'
  have hr' : Stream'.cons d r = r' := Stream'.eta r'
  have heq : realVal r₁ + realVal r₂ = realVal r + (c : ℝ) := by
    have h1 := realVal_cons d₁ r₁
    have h2 := realVal_cons d₂ r₂
    have h3 := realVal_cons d r
    rw [hr₁'] at h1
    rw [hr₂'] at h2
    rw [hr'] at h3
    dsimp only at heq'
    rw [h1, h2, h3] at heq'
    have heq10 : ((d₁ : ℕ) : ℝ) + realVal r₁ + (((d₂ : ℕ) : ℝ) + realVal r₂) =
        ((d : ℕ) : ℝ) + realVal r + 10 * (c' : ℝ) := by
      linarith
    have hc_cast : (c : ℝ) =
        10 * (c' : ℝ) + ((d : ℕ) : ℝ) - ((d₁ : ℕ) : ℝ) - ((d₂ : ℕ) : ℝ) := by
      dsimp [c]
      push_cast
      ring
    linarith
  have hc_valid : c ∈ addValidCarries := carry_mem_addValidCarries_of_realVal_eq heq
  refine ⟨⟨{⟨r₁, r₂, r, c⟩},
      ⟨Stream'.cons d₁ r₁, Stream'.cons d₂ r₂,
        Stream'.cons ⟨((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) % 10).toNat, by omega⟩ r,
        (((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) / 10⟩⟩,
    ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hc_valid, heq⟩
  · simp [hd_fin, hs_div, hr₁', hr₂', hr']

/-- `addSpec` is contained in `ind (addRules.extendWith addCoaxioms)`. -/
theorem addSpec_subset_ind_extendWith :
    addSpec ⊆ (addRules.extendWith addCoaxioms).ind := by
  rw [ind_extendWith_addRules_eq]
  exact fun _ hj => hj.1

/-- Completeness of `addRules` with `addCoaxioms` via bounded coinduction. -/
theorem addSpec_subset_gen :
    addSpec ⊆ InferenceSystem.gen addRules addCoaxioms :=
  InferenceSystem.bounded_coinduction isConsistent_addSpec addSpec_subset_ind_extendWith

/-- Error functional `|⟦r⟧ + c - ⟦r₁⟧ - ⟦r₂⟧|` measuring deviation from `⟦r₁⟧ + ⟦r₂⟧ = ⟦r⟧ + c`. -/
noncomputable def addErr (j : AddJudgement) : ℝ :=
  |realVal j.sum + (j.carry : ℝ) - realVal j.lhs - realVal j.rhs|

/-- Definitional formula for `addErr`. -/
theorem addErr_def (j : AddJudgement) :
    addErr j = |realVal j.sum + (j.carry : ℝ) - realVal j.lhs - realVal j.rhs| := by rfl

/-- `addErr j = 0` iff the real-addition equation holds for `j`. -/
theorem addErr_eq_zero_iff (j : AddJudgement) :
    addErr j = 0 ↔ realVal j.lhs + realVal j.rhs = realVal j.sum + (j.carry : ℝ) := by
  cases j
  rw [addErr_def, abs_eq_zero]
  constructor <;> intro h <;> linarith

/-- Every coaxiom `j ∈ addCoaxioms` has error at most `3`. -/
theorem addErr_le_three_of_mem_addCoaxioms {j : AddJudgement} (hj : j ∈ addCoaxioms) :
    addErr j ≤ 3 := by
  have hc : j.carry = -1 ∨ j.carry = 0 ∨ j.carry = 1 ∨ j.carry = 2 := by
    simpa [addCoaxioms_def, addValidCarries_def] using hj
  have hlo : (-1 : ℝ) ≤ (j.carry : ℝ) := by
    rcases hc with h | h | h | h <;> rw [h] <;> norm_num
  have hhi : (j.carry : ℝ) ≤ 2 := by
    rcases hc with h | h | h | h <;> rw [h] <;> norm_num
  have hl0 := realVal_nonneg j.lhs
  have hl1 := realVal_le_one j.lhs
  have hr0 := realVal_nonneg j.rhs
  have hr1 := realVal_le_one j.rhs
  have hs0 := realVal_nonneg j.sum
  have hs1 := realVal_le_one j.sum
  rw [addErr_def, abs_le]
  constructor <;> linarith

/-- Any single rule step of `addRules` contracts `addErr` by `10⁻¹`. -/
theorem addErr_rule {j j' : AddJudgement} (hr : ⟨{j}, j'⟩ ∈ addRules) :
    addErr j' = (10 : ℝ)⁻¹ * addErr j := by
  rcases hr with ⟨r₁, r₂, r, d₁, d₂, c, hru⟩
  have hprem := congrArg InferenceRule.premises hru
  have hconc := congrArg InferenceRule.conclusion hru
  dsimp only at hprem hconc
  have hj_eq : j = ⟨r₁, r₂, r, c⟩ := by
    have hmem : j ∈ ({⟨r₁, r₂, r, c⟩} : Set AddJudgement) := by
      rw [← hprem]
      exact Set.mem_singleton j
    simpa using hmem
  subst hj_eq
  rw [hconc]
  let s : ℤ := ((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c
  let d : Fin 10 := ⟨(s % 10).toNat, by omega⟩
  have hd_cast : ((d : ℕ) : ℤ) = s % 10 := by
    dsimp [d]
    exact Int.toNat_of_nonneg (Int.emod_nonneg s (by decide))
  have hdecomp : 10 * (s / 10) + ((d : ℕ) : ℤ) = ((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c := by
    rw [hd_cast]
    omega
  have hdecompR : 10 * ((s / 10 : ℤ) : ℝ) + ((d : ℕ) : ℝ) =
      ((d₁ : ℕ) : ℝ) + ((d₂ : ℕ) : ℝ) + (c : ℝ) := by
    exact_mod_cast hdecomp
  rw [addErr_def, addErr_def]
  dsimp only
  rw [realVal_cons d₁ r₁, realVal_cons d₂ r₂, realVal_cons d r]
  have hid :
      (10 : ℝ)⁻¹ * (((d : ℕ) : ℝ) + realVal r) + ((s / 10 : ℤ) : ℝ) -
        (10 : ℝ)⁻¹ * (((d₁ : ℕ) : ℝ) + realVal r₁) -
        (10 : ℝ)⁻¹ * (((d₂ : ℕ) : ℝ) + realVal r₂) =
      (10 : ℝ)⁻¹ * (realVal r + (c : ℝ) - realVal r₁ - realVal r₂) := by
    linarith
  rw [hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ)⁻¹)]

/-- If a conclusion of `addRules` has error `≥ 4 * 10⁻¹`, then the required premise carry lies
outside `{-1, 0, 1, 2}`. -/
theorem addRules_carry_notMem_of_err_ge {r₁ r₂ r : DigitSeq} {d₁ d₂ d : Fin 10} {c' : ℤ}
    (hge : 4 * (10 : ℝ)⁻¹ ≤
      addErr ⟨Stream'.cons d₁ r₁, Stream'.cons d₂ r₂, Stream'.cons d r, c'⟩) :
    10 * c' + ((d : ℕ) : ℤ) - ((d₁ : ℕ) : ℤ) - ((d₂ : ℕ) : ℤ) ∉ addValidCarries := by
  intro hc
  let c : ℤ := 10 * c' + ((d : ℕ) : ℤ) - ((d₁ : ℕ) : ℤ) - ((d₂ : ℕ) : ℤ)
  have hle3 : addErr ⟨r₁, r₂, r, c⟩ ≤ 3 := addErr_le_three_of_mem_addCoaxioms hc
  have hmul :
      addErr ⟨Stream'.cons d₁ r₁, Stream'.cons d₂ r₂, Stream'.cons d r, c'⟩ =
        (10 : ℝ)⁻¹ * addErr ⟨r₁, r₂, r, c⟩ := by
    rw [addErr_def, addErr_def]
    dsimp only
    rw [realVal_cons d₁ r₁, realVal_cons d₂ r₂, realVal_cons d r]
    have hc_cast : (c : ℝ) =
        10 * (c' : ℝ) + ((d : ℕ) : ℝ) - ((d₁ : ℕ) : ℝ) - ((d₂ : ℕ) : ℝ) := by
      dsimp [c]
      push_cast
      ring
    have hid :
        (10 : ℝ)⁻¹ * (((d : ℕ) : ℝ) + realVal r) + (c' : ℝ) -
          (10 : ℝ)⁻¹ * (((d₁ : ℕ) : ℝ) + realVal r₁) -
          (10 : ℝ)⁻¹ * (((d₂ : ℕ) : ℝ) + realVal r₂) =
        (10 : ℝ)⁻¹ * (realVal r + (c : ℝ) - realVal r₁ - realVal r₂) := by
      linarith
    rw [hid, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (10 : ℝ)⁻¹)]
  linarith

/-- Any approximated proof tree of level `n` for `(addRules, addCoaxioms)` has root error at most
`3 * 10⁻ⁿ`. -/
theorem approxProofTree_add_err_le :
    ∀ (n : ℕ) (t : CITree AddJudgement),
      IsApproxProofTree addRules addCoaxioms n t →
        addErr t.root ≤ 3 * (10 : ℝ)⁻¹ ^ n
  | 0, t, ht => by
    rw [isApproxProofTree_zero] at ht
    have hmem : t.root ∈ (addRules.extendWith addCoaxioms).ind :=
      (mem_ind_iff_exists_wf_proofTree (addRules.extendWith addCoaxioms) t.root).mpr
        ⟨t, ht.1, ht.2, rfl⟩
    rw [ind_extendWith_addRules_eq] at hmem
    simpa using addErr_le_three_of_mem_addCoaxioms hmem
  | n + 1, t, ht => by
    rw [isApproxProofTree_succ] at ht
    obtain ⟨ru, hru, T, _, hroot, hsub, rfl⟩ := ht
    rcases hru with ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩
    let j : AddJudgement := ⟨r₁, r₂, r, c⟩
    let s_conc : AddJudgement :=
      ⟨Stream'.cons d₁ r₁, Stream'.cons d₂ r₂,
        Stream'.cons ⟨((((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) % 10).toNat, by omega⟩ r,
        (((d₁ : ℕ) : ℤ) + ((d₂ : ℕ) : ℤ) + c) / 10⟩
    have hj_mem : j ∈ CITree.root '' T := by
      rw [hroot]
      exact Set.mem_singleton j
    obtain ⟨s, hsT, hsroot⟩ := hj_mem
    have hs_err : addErr s.root ≤ 3 * (10 : ℝ)⁻¹ ^ n :=
      approxProofTree_add_err_le n s (hsub s hsT)
    rw [hsroot] at hs_err
    have hrule_mem : ⟨{j}, s_conc⟩ ∈ addRules := ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩
    have hstep := addErr_rule hrule_mem
    simp only [CITree.root_ruleStack]
    change addErr s_conc ≤ 3 * (10 : ℝ)⁻¹ ^ (n + 1)
    rw [hstep, pow_succ']
    linarith

/-- If `addErr j' ≥ 4 * 10⁻ⁿ`, then `j'` admits no approximated proof tree of level `n`. -/
theorem not_exists_approxProofTree_of_addErr_ge {n : ℕ} {j' : AddJudgement}
    (hge : 4 * (10 : ℝ)⁻¹ ^ n ≤ addErr j') :
    ¬ ∃ t : CITree AddJudgement, IsApproxProofTree addRules addCoaxioms n t ∧ t.root = j' := by
  rintro ⟨t, ht, rfl⟩
  have hle := approxProofTree_add_err_le n t ht
  have hpos : (0 : ℝ) < (10 : ℝ)⁻¹ ^ n := by positivity
  linarith

/-- Soundness of `addRules` with `addCoaxioms`: every generated judgement belongs to `addSpec`. -/
theorem gen_add_subset_addSpec :
    InferenceSystem.gen addRules addCoaxioms ⊆ addSpec := by
  intro j hj
  have hcarry : j ∈ addCoaxioms := by
    rw [← ind_extendWith_addRules_eq]
    exact InferenceSystem.gen_subset_ind_extendWith _ _ hj
  refine ⟨hcarry, ?_⟩
  by_contra hneq
  have hpos : 0 < addErr j :=
    lt_of_le_of_ne (abs_nonneg _) fun h => hneq ((addErr_eq_zero_iff j).mp h.symm)
  have htend : Filter.Tendsto (fun n : ℕ => 4 * (10 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ (10 : ℝ)⁻¹)
      (by norm_num : (10 : ℝ)⁻¹ < 1)).const_mul 4
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 4 * (10 : ℝ)⁻¹ ^ n < addErr j :=
    htend.eventually (gt_mem_nhds hpos)
  obtain ⟨n, hn⟩ := hev.exists
  have hex : ∃ t : CITree AddJudgement,
      IsApproxProofTree addRules addCoaxioms n t ∧ t.root = j :=
    (mem_gen_iff_forall_approxProofTree_of_finite addRules_finite_conclusion addCoaxioms j).mp hj n
  exact not_exists_approxProofTree_of_addErr_ge hn.le hex

/-- Exact characterization of `gen addRules addCoaxioms`. -/
theorem mem_gen_add_iff (j : AddJudgement) :
    j ∈ InferenceSystem.gen addRules addCoaxioms ↔ j ∈ addSpec :=
  ⟨fun hj => gen_add_subset_addSpec hj, fun hj => addSpec_subset_gen hj⟩

/-- Equivalence on valid carries `c ∈ {-1, 0, 1, 2}`: `add(r₁, r₂, r, c)` is derivable iff
`⟦r₁⟧ + ⟦r₂⟧ = ⟦r⟧ + c`. -/
theorem mem_gen_add_iff_of_carry {r₁ r₂ r : DigitSeq} {c : ℤ} (hc : c ∈ addValidCarries) :
    ⟨r₁, r₂, r, c⟩ ∈ InferenceSystem.gen addRules addCoaxioms ↔
      realVal r₁ + realVal r₂ = realVal r + (c : ℝ) := by
  rw [mem_gen_add_iff, addSpec_def]
  exact ⟨fun h => h.2, fun h => ⟨hc, h⟩⟩

/-- Unconditional equivalence: `j ∈ gen addRules addCoaxioms` iff
`⟦j.lhs⟧ + ⟦j.rhs⟧ = ⟦j.sum⟧ + j.carry`. -/
theorem mem_gen_add_iff_realVal (j : AddJudgement) :
    j ∈ InferenceSystem.gen addRules addCoaxioms ↔
      realVal j.lhs + realVal j.rhs = realVal j.sum + (j.carry : ℝ) := by
  rw [mem_gen_add_iff, addSpec_def]
  exact ⟨fun h => h.2, fun h => ⟨carry_mem_addValidCarries_of_realVal_eq h, h⟩⟩

/-! #### Concrete examples of valid real-number additions and necessity of `{-1, 0, 1, 2}` -/

/-- `add(0̄, 0̄, 9̄, -1)` is derivable (representing `0 + 0 = 1 + (-1)`). -/
theorem add_const_zero_const_nine_mem_gen :
    ⟨Stream'.const 0, Stream'.const 0, Stream'.const (9 : Fin 10), -1⟩ ∈
      InferenceSystem.gen addRules addCoaxioms := by
  refine (mem_gen_add_iff_of_carry (by simp [addValidCarries_def])).mpr ?_
  rw [realVal_const_zero, realVal_const_nine]
  norm_num

/-- `add(9̄, 9̄, 0̄, 2)` is derivable (representing `1 + 1 = 0 + 2`). -/
theorem add_const_nine_const_zero_mem_gen :
    ⟨Stream'.const (9 : Fin 10), Stream'.const (9 : Fin 10), Stream'.const 0, 2⟩ ∈
      InferenceSystem.gen addRules addCoaxioms := by
  refine (mem_gen_add_iff_of_carry (by simp [addValidCarries_def])).mpr ?_
  rw [realVal_const_zero, realVal_const_nine]
  norm_num

/-- `add(1::0̄, 1::0̄, 1::9̄, 0)` is derivable (representing `0.1 + 0.1 = 0.1999... + 0`). -/
theorem add_one_zeros_one_nines_mem_gen :
    ⟨Stream'.cons 1 (Stream'.const 0), Stream'.cons 1 (Stream'.const 0),
      Stream'.cons 1 (Stream'.const (9 : Fin 10)), 0⟩ ∈
      InferenceSystem.gen addRules addCoaxioms := by
  refine (mem_gen_add_iff_of_carry (by simp [addValidCarries_def])).mpr ?_
  rw [realVal_cons, realVal_cons, realVal_const_zero, realVal_const_nine]
  norm_num

/-- `add(1::9̄, 1::9̄, 4::0̄, 0)` is derivable (representing `0.1999... + 0.1999... = 0.4 + 0`). -/
theorem add_one_nines_four_zeros_mem_gen :
    ⟨Stream'.cons 1 (Stream'.const (9 : Fin 10)),
      Stream'.cons 1 (Stream'.const (9 : Fin 10)),
      Stream'.cons (4 : Fin 10) (Stream'.const 0), 0⟩ ∈
      InferenceSystem.gen addRules addCoaxioms := by
  refine (mem_gen_add_iff_of_carry (by simp [addValidCarries_def])).mpr ?_
  rw [realVal_cons, realVal_cons, realVal_const_zero, realVal_const_nine]
  norm_num

private lemma isClosed_addCoaxioms01 :
    (addRules.extendWith { j : AddJudgement | j.carry ∈ ({0, 1} : Set ℤ) }).IsClosed
      { j : AddJudgement | j.carry ∈ ({0, 1} : Set ℤ) } := by
  rw [InferenceSystem.isClosed_iff_forall]
  rintro ru (hru | ⟨j, hj, rfl⟩) hprem
  · rcases hru with ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩
    have hc : c ∈ ({0, 1} : Set ℤ) := hprem (Set.mem_singleton _)
    have hd₁ : (d₁ : ℕ) < 10 := d₁.isLt
    have hd₂ : (d₂ : ℕ) < 10 := d₂.isLt
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hc ⊢
    omega
  · exact hj

/-- Restricting coaxioms to `{0, 1}` is incomplete even for carry-`0` additions:
`add(1::0̄, 1::0̄, 1::9̄, 0)` cannot be derived using only `{0, 1}` carries as coaxioms. -/
theorem add_one_zeros_one_nines_notMem_gen01 :
    ⟨Stream'.cons 1 (Stream'.const 0), Stream'.cons 1 (Stream'.const 0),
      Stream'.cons 1 (Stream'.const (9 : Fin 10)), 0⟩ ∉
      InferenceSystem.gen addRules { j : AddJudgement | j.carry ∈ ({0, 1} : Set ℤ) } := by
  intro h
  have hcons := InferenceSystem.isConsistent_gen _ _ h
  rcases hcons with ⟨ru, ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩, hprem, hconc⟩
  have hind : ⟨r₁, r₂, r, c⟩ ∈
      (addRules.extendWith { j : AddJudgement | j.carry ∈ ({0, 1} : Set ℤ) }).ind :=
    InferenceSystem.gen_subset_ind_extendWith _ _ (hprem (Set.mem_singleton _))
  have hc01 : c = 0 ∨ c = 1 :=
    InferenceSystem.ind_principle isClosed_addCoaxioms01 hind
  obtain ⟨hlhs, hrhs, hsum, hcarry⟩ := AddJudgement.mk.inj hconc
  have hd₁ : d₁ = 1 := by
    have := congrArg Stream'.head hlhs
    simpa using this
  have hd₂ : d₂ = 1 := by
    have := congrArg Stream'.head hrhs
    simpa using this
  have hhd : ((1 : Fin 10) : ℕ) = 1 := rfl
  have hsum_head := congrArg (fun s : DigitSeq => (s.head : ℕ)) hsum
  dsimp only [Stream'.head_cons] at hsum_head
  subst hd₁ hd₂
  rw [hhd] at hsum_head hcarry
  omega

/-- Restricting coaxioms to `{0, 1}` also fails to derive `add(1::9̄, 1::9̄, 4::0̄, 0)`. -/
theorem add_one_nines_four_zeros_notMem_gen01 :
    ⟨Stream'.cons 1 (Stream'.const (9 : Fin 10)),
      Stream'.cons 1 (Stream'.const (9 : Fin 10)),
      Stream'.cons (4 : Fin 10) (Stream'.const 0), 0⟩ ∉
      InferenceSystem.gen addRules { j : AddJudgement | j.carry ∈ ({0, 1} : Set ℤ) } := by
  intro h
  have hcons := InferenceSystem.isConsistent_gen _ _ h
  rcases hcons with ⟨ru, ⟨r₁, r₂, r, d₁, d₂, c, rfl⟩, hprem, hconc⟩
  have hind : ⟨r₁, r₂, r, c⟩ ∈
      (addRules.extendWith { j : AddJudgement | j.carry ∈ ({0, 1} : Set ℤ) }).ind :=
    InferenceSystem.gen_subset_ind_extendWith _ _ (hprem (Set.mem_singleton _))
  have hc01 : c = 0 ∨ c = 1 :=
    InferenceSystem.ind_principle isClosed_addCoaxioms01 hind
  obtain ⟨hlhs, hrhs, hsum, hcarry⟩ := AddJudgement.mk.inj hconc
  have hd₁ : d₁ = 1 := by
    have := congrArg Stream'.head hlhs
    simpa using this
  have hd₂ : d₂ = 1 := by
    have := congrArg Stream'.head hrhs
    simpa using this
  have hsum_head := congrArg (fun s : DigitSeq => (s.head : ℕ)) hsum
  dsimp only [Stream'.head_cons] at hsum_head
  have h1 : ((1 : Fin 10) : ℕ) = 1 := rfl
  have h4 : ((4 : Fin 10) : ℕ) = 4 := rfl
  subst hd₁ hd₂
  rw [h1, h4] at hsum_head
  rw [h1] at hcarry
  omega

/-! #### Unsoundness when all integer carries are allowed as coaxioms -/

/-- When every `c : ℤ` is permitted as a coaxiom (`Set.univ`), the invalid judgement
`add(0̄, 0̄, 0̄, 1)` becomes derivable. -/
theorem add_const_zero_carry_one_mem_gen_univ :
    ⟨Stream'.const 0, Stream'.const 0, Stream'.const 0, 1⟩ ∈
      InferenceSystem.gen addRules Set.univ := by
  let S : Set AddJudgement :=
    { j : AddJudgement |
      ∃ k : ℕ, j = ⟨Stream'.const 0, Stream'.const 0, Stream'.const 0, (10 : ℤ) ^ k⟩ }
  have hcons : addRules.IsConsistent S := by
    rintro j ⟨k, rfl⟩
    let j' : AddJudgement :=
      ⟨Stream'.const 0, Stream'.const 0, Stream'.const 0, (10 : ℤ) ^ (k + 1)⟩
    have hpow : (10 : ℤ) ^ (k + 1) = (10 : ℤ) ^ k * 10 := pow_succ (10 : ℤ) k
    have hs_mod : (10 : ℤ) ^ (k + 1) % 10 = 0 := by
      rw [hpow]
      omega
    have hs_div : (10 : ℤ) ^ (k + 1) / 10 = (10 : ℤ) ^ k := by
      rw [hpow]
      omega
    have hcons0 : Stream'.cons (0 : Fin 10) (Stream'.const 0) = Stream'.const 0 :=
      (Stream'.const_eq (0 : Fin 10)).symm
    have h0 : (((0 : Fin 10) : ℕ) : ℤ) + (((0 : Fin 10) : ℕ) : ℤ) + (10 : ℤ) ^ (k + 1) =
        (10 : ℤ) ^ (k + 1) := by
      change (0 : ℤ) + (0 : ℤ) + (10 : ℤ) ^ (k + 1) = (10 : ℤ) ^ (k + 1)
      ring
    have hrule :
        ⟨{j'}, ⟨Stream'.const 0, Stream'.const 0, Stream'.const 0, (10 : ℤ) ^ k⟩⟩ ∈ addRules := by
      refine ⟨Stream'.const 0, Stream'.const 0, Stream'.const 0, 0, 0, (10 : ℤ) ^ (k + 1), ?_⟩
      congr 1
      refine AddJudgement.ext ?_ ?_ ?_ ?_
      · exact hcons0.symm
      · exact hcons0.symm
      · dsimp only
        have hzero :
            (⟨(((((0 : Fin 10) : ℕ) : ℤ) + (((0 : Fin 10) : ℕ) : ℤ) +
              (10 : ℤ) ^ (k + 1)) % 10).toNat, by omega⟩ : Fin 10) = 0 := by
          apply Fin.ext
          change (((((0 : Fin 10) : ℕ) : ℤ) + (((0 : Fin 10) : ℕ) : ℤ) +
              (10 : ℤ) ^ (k + 1)) % 10).toNat = 0
          rw [h0, hs_mod]
          rfl
        rw [hzero, hcons0]
      · dsimp only
        rw [h0, hs_div]
    refine ⟨_, hrule, ?_, rfl⟩
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨k + 1, rfl⟩
  have hsub : S ⊆ (addRules.extendWith Set.univ).ind := by
    intro j _
    exact InferenceSystem.isClosed_ind _
      ⟨InferenceRule.axiom j, InferenceSystem.axiom_mem_extendWith (Set.mem_univ j),
        Set.empty_subset _, rfl⟩
  exact InferenceSystem.bounded_coinduction hcons hsub ⟨0, by norm_num⟩

/-- `add(0̄, 0̄, 0̄, 1)` fails the real-addition equation (`0 + 0 ≠ 0 + 1`). -/
theorem add_const_zero_carry_one_invalid :
    realVal (Stream'.const 0) + realVal (Stream'.const 0) ≠
      realVal (Stream'.const 0) + ((1 : ℤ) : ℝ) := by
  simp

/-- `add(0̄, 0̄, 0̄, 1)` is excluded by the restricted coaxiom set `addCoaxioms`. -/
theorem add_const_zero_carry_one_notMem_gen :
    ⟨Stream'.const 0, Stream'.const 0, Stream'.const 0, 1⟩ ∉
      InferenceSystem.gen addRules addCoaxioms := by
  intro h
  have hspec := ((mem_gen_add_iff _).mp h).2
  exact add_const_zero_carry_one_invalid hspec

end RealAddition

end Papers.arxiv_1808_02943
