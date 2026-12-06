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

public import Papers.arxiv_1808_02943.TreesAndGraphs
public import Papers.arxiv_1808_02943.InferenceSystems
public import Mathlib.Data.Set.Card

/-!
# Proof Trees, Approximated Proof Trees, and Approximating Proof Sequences

This module formalizes Section 4.2, the proof-theoretic part of Section 4.3, and the
proof-theoretic remarks in Section 7 from Francesco Dagnino's paper *Coaxioms: flexible
coinductive definitions by inference systems* (`arXiv:1808.02943v4`, DOI
`10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

- **Proof trees and rule stacking**: `CITree.IsProofTree`, `AlphabetTree.childrenLabels`,
  `AlphabetTree.IsProofTree`, `AlphabetTree.isProofTree_iff_canonicalOfCI`, `CITree.ruleStack`,
  `CITree.ruleStack_isProofTree`, `CITree.ruleStack_isWellFounded_iff`, `CITree.ruleStack_subtree`,
  and `CITree.IsProofTree.subtree`.
- **Inductive, coinductive, and coaxiom proof-tree semantics**:
  `mem_ind_iff_exists_wf_proofTree`, `exists_proofTree_of_isConsistent`,
  `mem_interiorFixedPoint_op_iff_exists_proofTree`, `mem_coind_iff_exists_proofTree`,
  `mem_gen_iff_exists_proofTree_wf`, and `mem_genCorules_iff_exists_proofTree_wf`.
- **Approximated proof trees**: `IsApproxProofTree`, `IsApproxProofTreeCorules`,
  `IsApproxProofTree.subtree`, `mem_iterate_op_ind_extendWith_iff_exists_approxProofTree`,
  `mem_gen_iff_exists_proofTree_forall_approxProofTree`,
  `mem_gen_iff_forall_approxProofTree_of_downwardContinuous`,
  `mem_gen_iff_forall_approxProofTree_of_finite`, and the corules counterparts
  `mem_iterate_op_ind_union_iff_exists_approxProofTreeCorules` and
  `mem_genCorules_iff_exists_proofTree_forall_approxProofTreeCorules`.
- **Approximating proof sequences and bounded systems**: `IsApproxSeq`, `IsStrongApproxSeq`,
  `IsStrongApproxSeq.isApproxSeq`, `mem_gen_tfae_approxSeq`, `InferenceSystem.IsBounded`,
  `IsApproxSeq.limSeq_isProofTree_of_isBounded`, and `mem_gen_tfae_approxSeq_of_isBounded`.

## Source correspondence

- `proof-trees.tex` (`arXiv:1808.02943v4`, §4.2–§4.3):
  - Definition 4.4 and rule stacking: `CITree.IsProofTree`, `AlphabetTree.IsProofTree`,
    `CITree.ruleStack`.
  - Lemma 4.5: `exists_proofTree_of_isConsistent`.
  - Theorem 4.6: `mem_interiorFixedPoint_op_iff_exists_proofTree`.
  - Corollary 4.7: `mem_gen_iff_exists_proofTree_wf`.
  - Definition 4.8, Proposition 4.9, Theorem 4.10, and Corollaries 4.11–4.12:
    `IsApproxProofTree`, `IsApproxProofTree.subtree`,
    `mem_iterate_op_ind_extendWith_iff_exists_approxProofTree`,
    `mem_gen_iff_exists_proofTree_forall_approxProofTree`,
    `mem_gen_iff_forall_approxProofTree_of_downwardContinuous`,
    `mem_gen_iff_forall_approxProofTree_of_finite`.
  - Definition 4.16, Theorem 4.17, Proposition 4.18, and Corollary 4.19: `IsApproxSeq`,
    `IsStrongApproxSeq`, `mem_gen_tfae_approxSeq`, `InferenceSystem.IsBounded`,
    `IsApproxSeq.limSeq_isProofTree_of_isBounded`, `mem_gen_tfae_approxSeq_of_isBounded`.
- `corules.tex` (`arXiv:1808.02943v4`, §7):
  - `mem_genCorules_iff_exists_proofTree_wf`, `IsApproxProofTreeCorules`,
    `mem_iterate_op_ind_union_iff_exists_approxProofTreeCorules`,
    `mem_genCorules_iff_exists_proofTree_forall_approxProofTreeCorules`.
-/

public section

namespace Papers.arxiv_1808_02943

open Function Set

/-! ### Auxiliary tree and graph-path lemmas -/

namespace CITree

variable {Lbl : Type*}

/-- Children of a node in a subtree of a `CITree` correspond to children at the shifted path. -/
@[simp, grind =] theorem children_subtree (t : CITree Lbl) {α : List Lbl} (hα : α ∈ t.paths)
    (β : List Lbl) : (t.subtree α hα).children β = t.children (α ++ β) := by
  ext a
  simp only [mem_children, paths_subtree, TreeLanguage.mem_subAt, List.append_assoc]

/-- Node label in a subtree of a `CITree` equals the node label at the concatenated path. -/
@[simp, grind =] theorem nodeLabel_subtree (t : CITree Lbl) {α : List Lbl} (hα : α ∈ t.paths)
    (β : List Lbl) : (t.subtree α hα).nodeLabel β = t.nodeLabel (α ++ β) := by
  cases β using List.reverseRecOn with
  | nil => simp
  | append_singleton β b => simp [← List.append_assoc]

/-- The roots of direct subtrees of `t` are precisely `t.children []`. -/
@[simp] theorem root_image_directSubtrees (t : CITree Lbl) :
    CITree.root '' t.directSubtrees = t.children [] := by
  ext a
  simp only [Set.mem_image, directSubtrees_iff]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩; exact hb
  · intro ha; exact ⟨t.subtree [a] ha, ⟨a, ha, rfl⟩, rfl⟩

/-- Map all node labels of a `CITree` along `f : Lbl₁ → Lbl₂`. -/
def map {Lbl₁ Lbl₂ : Type*} (f : Lbl₁ → Lbl₂) (t : CITree Lbl₁) : CITree Lbl₂ where
  root := f t.root
  paths :=
    { toTree :=
        ⟨{ β : List Lbl₂ | ∃ α ∈ t.paths, α.map f = β }, by
          intro β b ⟨α, hα, heq⟩
          cases α using List.reverseRecOn with
          | nil => simp at heq
          | append_singleton α' a =>
            rw [List.map_append, List.map_singleton] at heq
            have hlen : (α'.map f).length = β.length := by
              have h := congrArg List.length heq
              simpa using h
            exact ⟨α', t.paths.mem_of_append hα, (List.append_inj heq hlen).1⟩⟩
      root_mem' := ⟨[], t.paths.root_mem, rfl⟩ }

/-- Root of `t.map f`. -/
@[simp, grind =] theorem root_map {Lbl₁ Lbl₂ : Type*} (f : Lbl₁ → Lbl₂) (t : CITree Lbl₁) :
    (t.map f).root = f t.root := by rfl

/-- Path membership in `t.map f`. -/
@[simp, grind =] theorem mem_paths_map {Lbl₁ Lbl₂ : Type*} (f : Lbl₁ → Lbl₂) (t : CITree Lbl₁)
    (β : List Lbl₂) : β ∈ (t.map f).paths ↔ ∃ α ∈ t.paths, α.map f = β := Iff.rfl

/-- Node labels commute with `CITree.map`. -/
@[simp] theorem nodeLabel_map {Lbl₁ Lbl₂ : Type*} (f : Lbl₁ → Lbl₂) (t : CITree Lbl₁)
    (α : List Lbl₁) : (t.map f).nodeLabel (α.map f) = f (t.nodeLabel α) := by
  cases α using List.reverseRecOn with
  | nil => simp
  | append_singleton α a => simp

/-- When `f` is injective, children in `t.map f` are the `f`-image of children in `t`. -/
theorem children_map {Lbl₁ Lbl₂ : Type*} {f : Lbl₁ → Lbl₂} (hf : Injective f)
    (t : CITree Lbl₁) (α : List Lbl₁) : (t.map f).children (α.map f) = f '' t.children α := by
  ext b
  simp only [mem_children, mem_paths_map, Set.mem_image]
  constructor
  · rintro ⟨γ, hγ, heq⟩
    cases γ using List.reverseRecOn with
    | nil => simp at heq
    | append_singleton γ' c =>
      rw [List.map_append, List.map_singleton] at heq
      have hlen : (γ'.map f).length = (α.map f).length := by
        have h := congrArg List.length heq
        simpa using h
      obtain ⟨hmap, hfc⟩ := List.append_inj heq hlen
      have hγα : γ' = α := List.map_injective_iff.mpr hf hmap
      subst hγα
      exact ⟨c, hγ, List.singleton_injective hfc⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨α ++ [c], hc, by simp⟩

end CITree

namespace Digraph

variable {V : Type*}

/-- Every subtree of `Digraph.pathTree G v` equals `Digraph.pathTree G` at the subtree's root. -/
theorem subtree_pathTree (G : _root_.Digraph V) :
    ∀ (α : List V) (v : V) (hα : α ∈ (pathTree G v).paths),
      (pathTree G v).subtree α hα = pathTree G ((pathTree G v).nodeLabel α)
  | [], v, _ => by simp
  | u :: β, v, hα => by
    have hu : [u] ∈ (pathTree G v).paths :=
      (pathTree G v).paths.mem_of_append (β := β) (by simpa using hα)
    have hβ : β ∈ ((pathTree G v).subtree [u] hu).paths := by
      simpa [CITree.paths_subtree, TreeLanguage.mem_subAt] using hα
    have hsub_eq := subtree_pathTree_singleton G hu
    have hβ' : β ∈ (pathTree G u).paths := by rwa [hsub_eq] at hβ
    have hlab : (pathTree G u).nodeLabel β = (pathTree G v).nodeLabel (u :: β) := by
      have := (pathTree G v).nodeLabel_subtree hu β
      rwa [hsub_eq] at this
    have h1 : (pathTree G v).subtree (u :: β) hα = ((pathTree G v).subtree [u] hu).subtree β hβ :=
      ((pathTree G v).subtree_append hu hβ).symm
    have htr : ∀ (t : CITree V) (ht : β ∈ t.paths), t = pathTree G u →
        t.subtree β ht = (pathTree G u).subtree β hβ' := by
      rintro _ _ rfl; rfl
    rw [h1, htr _ hβ hsub_eq, subtree_pathTree G β u hβ', hlab]

/-- Direct children of the root of `Digraph.pathTree G v` equal `Digraph.adjSet G v`. -/
@[simp] theorem children_nil_pathTree (G : _root_.Digraph V) (v : V) :
    (pathTree G v).children [] = Digraph.adjSet G v := by
  ext u; simp [CITree.mem_children, isGraphPath_cons_cons]

/-- Children of any node `α` in `Digraph.pathTree G v` equal the adjacency set of its label. -/
theorem children_pathTree (G : _root_.Digraph V) {v : V} {α : List V}
    (hα : α ∈ (pathTree G v).paths) :
    (pathTree G v).children α = Digraph.adjSet G ((pathTree G v).nodeLabel α) := by
  have h1 : (pathTree G v).children α = ((pathTree G v).subtree α hα).children [] := by
    simp [CITree.children_subtree]
  rw [h1, subtree_pathTree G α v hα, children_nil_pathTree]

end Digraph

/-! ### Proof trees and rule stacking -/

section ProofTrees

variable {A U : Type*}

namespace CITree

/-- **Definition 4.4** (`proof-trees.tex:13-16`): a canonical children-injective tree `t` is a
**proof tree** in `I` when every node `α` satisfies `⟨t.children α, t.nodeLabel α⟩ ∈ I`. -/
@[expose] def IsProofTree (I : InferenceSystem U) (t : CITree U) : Prop :=
  ∀ α ∈ t.paths, ⟨t.children α, t.nodeLabel α⟩ ∈ I

/-- Unfolding lemma for `CITree.IsProofTree`. -/
theorem isProofTree_def {I : InferenceSystem U} {t : CITree U} :
    t.IsProofTree I ↔ ∀ α ∈ t.paths, ⟨t.children α, t.nodeLabel α⟩ ∈ I := Iff.rfl

/-- Existential rule characterization of `CITree.IsProofTree`. -/
theorem isProofTree_iff_exists_rule {I : InferenceSystem U} {t : CITree U} :
    t.IsProofTree I ↔
      ∀ α ∈ t.paths, ∃ r ∈ I, r.premises = t.children α ∧ r.conclusion = t.nodeLabel α := by
  refine ⟨fun ht α hα => ⟨⟨t.children α, t.nodeLabel α⟩, ht α hα, rfl, rfl⟩, fun h α hα => ?_⟩
  obtain ⟨r, hrI, hprem, hconc⟩ := h α hα
  rwa [← hprem, ← hconc]

/-- Rule membership at any node `α ∈ t.paths` of a proof tree. -/
theorem IsProofTree.rule_mem {I : InferenceSystem U} {t : CITree U} (ht : t.IsProofTree I)
    {α : List U} (hα : α ∈ t.paths) : ⟨t.children α, t.nodeLabel α⟩ ∈ I := ht α hα

/-- Rule membership at the root `[]` of a proof tree. -/
theorem IsProofTree.root_rule_mem {I : InferenceSystem U} {t : CITree U} (ht : t.IsProofTree I) :
    ⟨t.children [], t.root⟩ ∈ I := ht [] t.paths.root_mem

/-- Monotonicity of `CITree.IsProofTree` under inclusion of inference systems. -/
theorem IsProofTree.mono {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂) {t : CITree U}
    (ht : t.IsProofTree I₁) : t.IsProofTree I₂ := fun α hα => hI (ht α hα)

/-- Every subtree of a proof tree is itself a proof tree. -/
theorem IsProofTree.subtree {I : InferenceSystem U} {t : CITree U} (ht : t.IsProofTree I)
    (α : List U) (hα : α ∈ t.paths) : (t.subtree α hα).IsProofTree I := by
  intro β hβ
  rw [children_subtree, nodeLabel_subtree]
  exact ht (α ++ β) (by simpa [paths_subtree] using hβ)

/-- Recursive characterization of proof trees via direct subtrees. -/
theorem isProofTree_iff_directSubtrees {I : InferenceSystem U} {t : CITree U} :
    t.IsProofTree I ↔
      ⟨t.children [], t.root⟩ ∈ I ∧ ∀ s ∈ t.directSubtrees, s.IsProofTree I := by
  constructor
  · intro ht
    refine ⟨ht.root_rule_mem, ?_⟩
    rintro s ⟨a, ha, rfl⟩
    exact ht.subtree [a] ha
  · rintro ⟨hroot, hsub⟩ α hα
    cases α with
    | nil => exact hroot
    | cons a β =>
      have ha : [a] ∈ t.paths := t.paths.mem_of_append (β := β) (by simpa using hα)
      have hs : t.subtree [a] ha ∈ t.directSubtrees := directSubtrees_iff.mpr ⟨a, ha, rfl⟩
      have hβ : β ∈ (t.subtree [a] ha).paths := by
        simpa [paths_subtree, TreeLanguage.mem_subAt] using hα
      simpa [children_subtree, nodeLabel_subtree] using hsub _ hs β hβ

/-- Stack a rule conclusion `c` above a set of subtrees `T`, building the `CITree` with root `c`
and direct subtrees given by `T`. -/
@[expose] def ruleStack (c : U) (T : Set (CITree U)) : CITree U where
  root := c
  paths :=
    { toTree :=
        ⟨{ α : List U | α = [] ∨ ∃ s ∈ T, ∃ β ∈ s.paths, α = s.root :: β }, by
          intro α a h
          rcases h with hnil | ⟨s, hsT, β, hβ, heq⟩
          · exact absurd hnil (List.append_ne_nil_of_right_ne_nil α (List.cons_ne_nil a []))
          · cases α with
            | nil => exact Or.inl rfl
            | cons x α' =>
              rw [List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              exact Or.inr ⟨s, hsT, α', s.paths.mem_of_append hβ, rfl⟩⟩
      root_mem' := Or.inl rfl }

/-- Root label of `CITree.ruleStack c T`. -/
@[simp, grind =] theorem root_ruleStack (c : U) (T : Set (CITree U)) :
    (ruleStack c T).root = c := by rfl

/-- Path membership in `CITree.ruleStack c T`. -/
@[simp, grind =] theorem mem_paths_ruleStack (c : U) (T : Set (CITree U)) (α : List U) :
    α ∈ (ruleStack c T).paths ↔ α = [] ∨ ∃ s ∈ T, ∃ β ∈ s.paths, α = s.root :: β := Iff.rfl

/-- Cons-path characterization for `CITree.ruleStack`. -/
theorem mem_paths_ruleStack_cons {c : U} {T : Set (CITree U)} {a : U} {β : List U} :
    a :: β ∈ (ruleStack c T).paths ↔ ∃ s ∈ T, s.root = a ∧ β ∈ s.paths := by
  simp only [mem_paths_ruleStack, List.cons_ne_nil, false_or, List.cons.injEq]
  exact ⟨fun ⟨s, hsT, _, hγ, h1, h2⟩ => ⟨s, hsT, h1.symm, h2 ▸ hγ⟩,
    fun ⟨s, hsT, h1, hβ⟩ => ⟨s, hsT, β, hβ, h1.symm, rfl⟩⟩

/-- Every `s ∈ T` contributes `[s.root]` to `(ruleStack c T).paths`. -/
theorem singleton_root_mem_paths_ruleStack {c : U} {T : Set (CITree U)} {s : CITree U}
    (hs : s ∈ T) : [s.root] ∈ (ruleStack c T).paths :=
  mem_paths_ruleStack_cons.mpr ⟨s, hs, rfl, s.paths.root_mem⟩

/-- Children at the root of `CITree.ruleStack c T` are the roots of trees in `T`. -/
@[simp] theorem children_ruleStack_nil (c : U) (T : Set (CITree U)) :
    (ruleStack c T).children [] = CITree.root '' T := by
  ext a
  simp only [mem_children, List.nil_append, mem_paths_ruleStack_cons, Set.mem_image]
  exact ⟨fun ⟨s, hs, hr, _⟩ => ⟨s, hs, hr⟩, fun ⟨s, hs, hr⟩ => ⟨s, hs, hr, s.paths.root_mem⟩⟩

/-- Node labels along `s.root :: β` in `ruleStack c T` agree with `s.nodeLabel β`. -/
@[simp] theorem nodeLabel_ruleStack_cons (c : U) (T : Set (CITree U)) (s : CITree U)
    (β : List U) : (ruleStack c T).nodeLabel (s.root :: β) = s.nodeLabel β := by
  cases s
  cases β using List.reverseRecOn with
  | nil => simp
  | append_singleton β b =>
    rw [← List.cons_append, nodeLabel_append_singleton, nodeLabel_append_singleton]

/-- When roots are distinct on `T`, children of `s.root :: β` in `ruleStack c T` match `s`. -/
theorem children_ruleStack_cons {c : U} {T : Set (CITree U)} (hinj : Set.InjOn CITree.root T)
    {s : CITree U} (hs : s ∈ T) (β : List U) :
    (ruleStack c T).children (s.root :: β) = s.children β := by
  ext b
  simp only [mem_children, List.cons_append, mem_paths_ruleStack_cons]
  refine ⟨fun ⟨s', hs', heq, hmem⟩ => ?_, fun hmem => ⟨s, hs, rfl, hmem⟩⟩
  have hs_eq : s' = s := hinj hs' hs heq
  exact hs_eq ▸ hmem

/-- When roots are distinct on `T`, the subtree of `ruleStack c T` at `[s.root]` is `s`. -/
theorem ruleStack_subtree {c : U} {T : Set (CITree U)} (hinj : Set.InjOn CITree.root T)
    {s : CITree U} (hs : s ∈ T) (hs_mem : [s.root] ∈ (ruleStack c T).paths) :
    (ruleStack c T).subtree [s.root] hs_mem = s := by
  ext α
  · simp
  · simp only [paths_subtree, TreeLanguage.mem_subAt, List.singleton_append,
      mem_paths_ruleStack_cons]
    refine ⟨fun ⟨s', hs', heq, hmem⟩ => ?_, fun hα => ⟨s, hs, rfl, hα⟩⟩
    have hs_eq : s' = s := hinj hs' hs heq
    exact hs_eq ▸ hmem

/-- When roots are distinct on `T`, the direct subtrees of `ruleStack c T` are exactly `T`. -/
theorem directSubtrees_ruleStack {c : U} {T : Set (CITree U)} (hinj : Set.InjOn CITree.root T) :
    (ruleStack c T).directSubtrees = T := by
  ext s
  simp only [directSubtrees_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : [a] ∈ (ruleStack c T).paths := ha
    rw [mem_paths_ruleStack_cons] at ha'
    obtain ⟨s', hs', rfl, _⟩ := ha'
    rwa [show (ruleStack c T).subtree [s'.root] ha = s' from ruleStack_subtree hinj hs' ha]
  · intro hs
    have hs_mem := singleton_root_mem_paths_ruleStack (c := c) hs
    exact ⟨s.root, hs_mem, (ruleStack_subtree hinj hs hs_mem).symm⟩

/-- Every `CITree` equals the `ruleStack` of its root over its direct subtrees. -/
theorem eq_ruleStack_directSubtrees (t : CITree U) : t = ruleStack t.root t.directSubtrees := by
  ext α
  · simp
  · simp only [mem_paths_ruleStack]
    constructor
    · intro hα
      cases α with
      | nil => exact Or.inl rfl
      | cons a β =>
        have ha : [a] ∈ t.paths := t.paths.mem_of_append (β := β) (by simpa using hα)
        refine Or.inr ⟨t.subtree [a] ha, directSubtrees_iff.mpr ⟨a, ha, rfl⟩, β, ?_, rfl⟩
        simpa [paths_subtree, TreeLanguage.mem_subAt] using hα
    · rintro (rfl | ⟨s, hs, β, hβ, rfl⟩)
      · exact t.paths.root_mem
      · obtain ⟨a, ha, rfl⟩ := directSubtrees_iff.mp hs
        change [a] ++ β ∈ t.paths
        exact hβ

/-- `ruleStack c T` is a proof tree in `I` iff the top rule is in `I` and every subtree in `T` is
a proof tree in `I`, provided roots are injective on `T`. -/
theorem ruleStack_isProofTree_iff {I : InferenceSystem U} {c : U} {T : Set (CITree U)}
    (hinj : Set.InjOn CITree.root T) :
    (ruleStack c T).IsProofTree I ↔ ⟨CITree.root '' T, c⟩ ∈ I ∧ ∀ s ∈ T, s.IsProofTree I := by
  rw [isProofTree_iff_directSubtrees, children_ruleStack_nil, root_ruleStack,
    directSubtrees_ruleStack hinj]

/-- `ruleStack c T` is a proof tree in `I` when roots are distinct on `T`, the stacked rule is in
`I`, and every `s ∈ T` is a proof tree in `I`. -/
theorem ruleStack_isProofTree {I : InferenceSystem U} {c : U} {T : Set (CITree U)}
    (hinj : Set.InjOn CITree.root T) (hrule : ⟨CITree.root '' T, c⟩ ∈ I)
    (hsub : ∀ s ∈ T, s.IsProofTree I) : (ruleStack c T).IsProofTree I :=
  (ruleStack_isProofTree_iff hinj).mpr ⟨hrule, hsub⟩

/-- `ruleStack c T` is well-founded iff every subtree in `T` is well-founded, provided roots are
injective on `T`. -/
theorem ruleStack_isWellFounded_iff {c : U} {T : Set (CITree U)}
    (hinj : Set.InjOn CITree.root T) :
    (ruleStack c T).IsWellFounded ↔ ∀ s ∈ T, s.IsWellFounded := by
  rw [isWellFounded_def, TreeLanguage.isWellFounded_iff_forall_exists_notMem]
  constructor
  · intro hwf s hs
    rw [isWellFounded_def, TreeLanguage.isWellFounded_iff_forall_exists_notMem]
    intro f
    let g : ℕ → U := fun n => match n with | 0 => s.root | n + 1 => f n
    obtain ⟨n, hn⟩ := hwf g
    cases n with
    | zero => simp at hn
    | succ n =>
      refine ⟨n, fun hmem => hn ?_⟩
      have hof : List.ofFn (fun i : Fin (n + 1) => g i) =
          s.root :: List.ofFn (fun i : Fin n => f i) := by
        rw [List.ofFn_succ]
        simp [g]
      rw [hof]
      exact mem_paths_ruleStack_cons.mpr ⟨s, hs, rfl, hmem⟩
  · intro hwf f
    by_cases h0 : [f 0] ∈ (ruleStack c T).paths
    · obtain ⟨s, hs, hroot, _⟩ := mem_paths_ruleStack_cons.mp h0
      have hwf_s := hwf s hs
      rw [isWellFounded_def, TreeLanguage.isWellFounded_iff_forall_exists_notMem] at hwf_s
      obtain ⟨n, hn⟩ := hwf_s (fun i => f (i + 1))
      refine ⟨n + 1, fun hmem => hn ?_⟩
      have hof : List.ofFn (fun i : Fin (n + 1) => f i) =
          f 0 :: List.ofFn (fun i : Fin n => f (i + 1)) := by
        rw [List.ofFn_succ]
        simp
      rw [hof] at hmem
      obtain ⟨s', hs', hs'_root, hmem'⟩ := mem_paths_ruleStack_cons.mp hmem
      have hs_eq : s' = s := hinj hs' hs (hs'_root.trans hroot.symm)
      exact hs_eq ▸ hmem'
    · exact ⟨1, fun hmem => h0 (by simpa using hmem)⟩

private theorem injOn_root_image {f : U → CITree U} {P : Set U}
    (hf : ∀ p ∈ P, (f p).root = p) : Set.InjOn CITree.root (f '' P) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ heq
  rw [hf p₁ hp₁, hf p₂ hp₂] at heq
  exact heq ▸ rfl

private theorem image_root_image {f : U → CITree U} {P : Set U}
    (hf : ∀ p ∈ P, (f p).root = p) : CITree.root '' (f '' P) = P := by
  ext p
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩; rwa [hf q hq]
  · intro hp; exact ⟨f p, ⟨p, hp, rfl⟩, hf p hp⟩

private theorem mem_paths_ruleStack_cons_image {c : U} {f : U → CITree U} {P : Set U}
    (hf : ∀ p ∈ P, (f p).root = p) {a : U} {β : List U} :
    a :: β ∈ (ruleStack c (f '' P)).paths ↔ a ∈ P ∧ β ∈ (f a).paths := by
  rw [mem_paths_ruleStack_cons]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, hroot, hβ⟩
    rw [hf p hp] at hroot
    exact hroot ▸ ⟨hp, hβ⟩
  · rintro ⟨ha, hβ⟩
    exact ⟨f a, ⟨a, ha, rfl⟩, hf a ha, hβ⟩

private theorem mem_domTrunc_ruleStack_succ_image {c : U} {f : U → CITree U} {P : Set U}
    (hf : ∀ p ∈ P, (f p).root = p) {n : ℕ} {α : List U} :
    α ∈ (ruleStack c (f '' P)).domTrunc (n + 1) ↔
      α = [] ∨ ∃ a ∈ P, ∃ β ∈ (f a).domTrunc n, α = a :: β := by
  simp only [mem_domTrunc]
  cases α with
  | nil => simp
  | cons a β =>
    simp only [mem_paths_ruleStack_cons_image hf, List.length_cons, Nat.add_le_add_iff_right,
      List.cons_ne_nil, List.cons.injEq, false_or]
    exact ⟨fun ⟨⟨ha, hβ⟩, hlen⟩ => ⟨a, ha, β, ⟨hβ, hlen⟩, rfl, rfl⟩,
      fun ⟨_, ha', _, ⟨hβ', hlen'⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨⟨ha', hβ'⟩, hlen'⟩⟩

end CITree

namespace AlphabetTree

/-- Set of labels attached to children of `α` in an `AlphabetTree`. -/
def childrenLabels {Lbl : Type*} (t : AlphabetTree A Lbl) (α : List A) : Set Lbl :=
  { u : Lbl | ∃ (β : List A) (hβ : β ∈ t.dom), β ∈ t.children α ∧ t.label ⟨β, hβ⟩ = u }

/-- Membership in `AlphabetTree.childrenLabels`. -/
@[simp, grind =] theorem mem_childrenLabels {Lbl : Type*} {t : AlphabetTree A Lbl}
    {α : List A} {u : Lbl} :
    u ∈ t.childrenLabels α ↔
      ∃ (β : List A) (hβ : β ∈ t.dom), β ∈ t.children α ∧ t.label ⟨β, hβ⟩ = u := Iff.rfl

/-- Characterization of `AlphabetTree.childrenLabels` by single-symbol extensions `α ++ [a]`. -/
theorem mem_childrenLabels_iff_exists_symbol {Lbl : Type*} {t : AlphabetTree A Lbl}
    {α : List A} {u : Lbl} :
    u ∈ t.childrenLabels α ↔
      ∃ (a : A) (ha : α ++ [a] ∈ t.dom), t.label ⟨α ++ [a], ha⟩ = u := by
  simp only [mem_childrenLabels, mem_children]
  constructor
  · rintro ⟨_, hβ, ⟨_, a, rfl⟩, rfl⟩; exact ⟨a, hβ, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨α ++ [a], ha, ⟨ha, a, rfl⟩, rfl⟩

/-- Child labels at `β` in `t.subtree α hα` equal child labels at `α ++ β` in `t`. -/
@[simp] theorem childrenLabels_subtree {Lbl : Type*} (t : AlphabetTree A Lbl) {α : List A}
    (hα : α ∈ t.dom) (β : List A) :
    (t.subtree α hα).childrenLabels β = t.childrenLabels (α ++ β) := by
  ext u
  simp only [mem_childrenLabels_iff_exists_symbol]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have ha' : α ++ (β ++ [a]) ∈ t.dom := ha
    refine ⟨a, by simpa [List.append_assoc] using ha', ?_⟩
    rw [label_subtree]
    exact congrArg t.label (Subtype.ext (List.append_assoc α β [a]))
  · rintro ⟨a, ha, rfl⟩
    have ha' : β ++ [a] ∈ (t.subtree α hα).dom := by
      simpa [dom_subtree, TreeLanguage.mem_subAt, List.append_assoc] using ha
    refine ⟨a, ha', ?_⟩
    rw [label_subtree]
    exact congrArg t.label (Subtype.ext (List.append_assoc α β [a]).symm)

/-- Child labels are preserved under alphabet equivalences `mapAlphabet`. -/
@[simp] theorem childrenLabels_mapAlphabet {A' Lbl : Type*} (b : A ≃ A')
    (t : AlphabetTree A Lbl) (β : List A') :
    (t.mapAlphabet b).childrenLabels β = t.childrenLabels (β.map b.symm) := by
  ext u
  simp only [mem_childrenLabels_iff_exists_symbol, mem_dom_mapAlphabet, List.map_append,
    List.map_singleton]
  constructor
  · rintro ⟨a', ha', rfl⟩
    refine ⟨b.symm a', ha', ?_⟩
    rw [label_mapAlphabet]
    exact (congrArg t.label (Subtype.ext (by simp))).symm
  · rintro ⟨a, ha, rfl⟩
    refine ⟨b a, by simpa using ha, ?_⟩
    rw [label_mapAlphabet]
    exact congrArg t.label (Subtype.ext (by simp))

/-- **Definition 4.4** (`proof-trees.tex:13-16`): an `AlphabetTree A U` is a **proof tree** in `I`
when it is children-injective and every node `α ∈ t.dom` satisfies
`⟨t.childrenLabels α, t.label ⟨α, hα⟩⟩ ∈ I`. -/
def IsProofTree (I : InferenceSystem U) (t : AlphabetTree A U) : Prop :=
  t.IsChildrenInjective ∧
    ∀ α (hα : α ∈ t.dom), ⟨t.childrenLabels α, t.label ⟨α, hα⟩⟩ ∈ I

/-- Unfolding lemma for `AlphabetTree.IsProofTree`. -/
theorem isProofTree_def {I : InferenceSystem U} {t : AlphabetTree A U} :
    t.IsProofTree I ↔
      t.IsChildrenInjective ∧
        ∀ α (hα : α ∈ t.dom), ⟨t.childrenLabels α, t.label ⟨α, hα⟩⟩ ∈ I := Iff.rfl

/-- Existential rule characterization of `AlphabetTree.IsProofTree`. -/
theorem isProofTree_iff_exists_rule {I : InferenceSystem U} {t : AlphabetTree A U} :
    t.IsProofTree I ↔
      t.IsChildrenInjective ∧
        ∀ α (hα : α ∈ t.dom),
          ∃ r ∈ I, r.premises = t.childrenLabels α ∧ r.conclusion = t.label ⟨α, hα⟩ := by
  refine and_congr_right fun _ =>
    ⟨fun h α hα => ⟨⟨t.childrenLabels α, t.label ⟨α, hα⟩⟩, h α hα, rfl, rfl⟩, fun h α hα => ?_⟩
  obtain ⟨r, hrI, hprem, hconc⟩ := h α hα
  rwa [← hprem, ← hconc]

/-- Every proof tree in `AlphabetTree` is children-injective. -/
theorem IsProofTree.isChildrenInjective {I : InferenceSystem U} {t : AlphabetTree A U}
    (ht : t.IsProofTree I) : t.IsChildrenInjective := ht.1

/-- Rule membership at any node `α ∈ t.dom` of an `AlphabetTree` proof tree. -/
theorem IsProofTree.rule_mem {I : InferenceSystem U} {t : AlphabetTree A U}
    (ht : t.IsProofTree I) {α : List A} (hα : α ∈ t.dom) :
    ⟨t.childrenLabels α, t.label ⟨α, hα⟩⟩ ∈ I := ht.2 α hα

/-- Monotonicity of `AlphabetTree.IsProofTree` under inclusion of inference systems. -/
theorem IsProofTree.mono {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂) {t : AlphabetTree A U}
    (ht : t.IsProofTree I₁) : t.IsProofTree I₂ := ⟨ht.1, fun α hα => hI (ht.2 α hα)⟩

/-- Every subtree of an `AlphabetTree` proof tree is a proof tree. -/
theorem IsProofTree.subtree {I : InferenceSystem U} {t : AlphabetTree A U}
    (ht : t.IsProofTree I) (α : List A) (hα : α ∈ t.dom) : (t.subtree α hα).IsProofTree I := by
  refine ⟨ht.1.subtree α hα, fun β hβ => ?_⟩
  rw [childrenLabels_subtree, label_subtree]
  exact ht.2 (α ++ β) (by simpa [dom_subtree] using hβ)

/-- `IsProofTree` is preserved under alphabet relabelling `mapAlphabet`. -/
theorem IsProofTree.mapAlphabet {A' : Type*} {I : InferenceSystem U} (b : A ≃ A')
    {t : AlphabetTree A U} (ht : t.IsProofTree I) : (t.mapAlphabet b).IsProofTree I := by
  refine ⟨fun β hβ a₁ a₂ ha₁ ha₂ heq => ?_, fun β hβ => ?_⟩
  · have hb1 : β.map b.symm ++ [b.symm a₁] ∈ t.dom := by
      simpa [List.map_append, List.map_singleton] using ha₁
    have hb2 : β.map b.symm ++ [b.symm a₂] ∈ t.dom := by
      simpa [List.map_append, List.map_singleton] using ha₂
    have heq' : t.label ⟨β.map b.symm ++ [b.symm a₁], hb1⟩ =
        t.label ⟨β.map b.symm ++ [b.symm a₂], hb2⟩ := by
      simpa [List.map_append, List.map_singleton] using heq
    exact b.symm.injective (ht.1 (β.map b.symm) hβ (b.symm a₁) (b.symm a₂) hb1 hb2 heq')
  · rw [childrenLabels_mapAlphabet, label_mapAlphabet]
    exact ht.2 (β.map b.symm) hβ

/-- `IsProofTree` is invariant under `AlphabetTree.Equiv`. -/
theorem IsProofTree.of_equiv {A' : Type*} {I : InferenceSystem U} {t₁ : AlphabetTree A U}
    {t₂ : AlphabetTree A' U} (heq : t₁.Equiv t₂) (ht₁ : t₁.IsProofTree I) : t₂.IsProofTree I := by
  obtain ⟨b, rfl⟩ := heq
  exact ht₁.mapAlphabet b

/-- Node labels along `t.labelPath α` in `t.canonicalOfCI` agree with `t.label ⟨α, hα⟩`. -/
theorem nodeLabel_canonicalOfCI_labelPath {Lbl : Type*} (t : AlphabetTree A Lbl) {α : List A}
    (hα : α ∈ t.dom) : t.canonicalOfCI.nodeLabel (t.labelPath α) = t.label ⟨α, hα⟩ := by
  cases α using List.reverseRecOn with
  | nil => rw [t.labelPath_nil, CITree.nodeLabel_nil, root_canonicalOfCI, AlphabetTree.root_def]
  | append_singleton α a =>
    rw [t.labelPath_append_singleton hα, CITree.nodeLabel_append_singleton]

/-- For a children-injective tree `t`, children of `t.labelPath α` in `t.canonicalOfCI` agree
with `t.childrenLabels α`. -/
theorem children_canonicalOfCI_labelPath {Lbl : Type*} (t : AlphabetTree A Lbl)
    (ht : t.IsChildrenInjective) {α : List A} (hα : α ∈ t.dom) :
    t.canonicalOfCI.children (t.labelPath α) = t.childrenLabels α := by
  ext u
  simp only [CITree.mem_children, mem_paths_canonicalOfCI, mem_childrenLabels_iff_exists_symbol]
  constructor
  · rintro ⟨β, hβ, hlp⟩
    have hpref : t.labelPath α <+: t.labelPath β := ⟨[u], hlp.symm⟩
    obtain ⟨δ, rfl⟩ := (t.labelPath_prefix_iff ht hα hβ).mpr hpref
    rw [t.labelPath_append hα hβ] at hlp
    have hsub_lp : (t.subtree α hα).labelPath δ = [u] := by
      have := congrArg (List.drop (t.labelPath α).length) hlp
      simpa using this
    have hlen : δ.length = 1 := by
      simpa [(t.subtree α hα).labelPath_length (by simpa [dom_subtree] using hβ)] using
        congrArg List.length hsub_lp
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    have ha_sub : ([] : List A) ++ [a] ∈ (t.subtree α hα).dom := by simpa using hβ
    change (t.subtree α hα).labelPath (([] : List A) ++ [a]) = [u] at hsub_lp
    rw [(t.subtree α hα).labelPath_append_singleton ha_sub, labelPath_nil, List.nil_append]
      at hsub_lp
    have hlbl_eq : (t.subtree α hα).label ⟨([] : List A) ++ [a], ha_sub⟩ = u :=
      List.singleton_injective hsub_lp
    refine ⟨a, hβ, ?_⟩
    rw [← hlbl_eq, label_subtree]
    exact congrArg t.label (Subtype.ext (by simp))
  · rintro ⟨a, ha, rfl⟩
    exact ⟨α ++ [a], ha, t.labelPath_append_singleton ha⟩

/-- An `AlphabetTree` is a proof tree in `I` iff it is children-injective and its canonical
`CITree` representation `t.canonicalOfCI` is a proof tree in `I`. -/
theorem isProofTree_iff_canonicalOfCI {I : InferenceSystem U} (t : AlphabetTree A U) :
    t.IsProofTree I ↔ t.IsChildrenInjective ∧ t.canonicalOfCI.IsProofTree I := by
  constructor
  · intro ht
    refine ⟨ht.1, fun γ hγ => ?_⟩
    obtain ⟨α, hα, rfl⟩ := (mem_paths_canonicalOfCI t).mp hγ
    rw [children_canonicalOfCI_labelPath t ht.1 hα, nodeLabel_canonicalOfCI_labelPath t hα]
    exact ht.2 α hα
  · rintro ⟨hci, hcan⟩
    refine ⟨hci, fun α hα => ?_⟩
    rw [← children_canonicalOfCI_labelPath t hci hα, ← nodeLabel_canonicalOfCI_labelPath t hα]
    exact hcan (t.labelPath α) ⟨α, hα, rfl⟩

/-- On a children-injective `AlphabetTree`, `IsProofTree I` is equivalent to
`t.canonicalOfCI.IsProofTree I`. -/
theorem IsChildrenInjective.isProofTree_iff_canonicalOfCI {I : InferenceSystem U}
    {t : AlphabetTree A U} (ht : t.IsChildrenInjective) :
    t.IsProofTree I ↔ t.canonicalOfCI.IsProofTree I := by
  rw [AlphabetTree.isProofTree_iff_canonicalOfCI]
  exact and_iff_right ht

end AlphabetTree

/-- For a `CITree U`, proof-tree validity on `t.toAlphabetTree` coincides with `t.IsProofTree I`.
-/
theorem CITree.toAlphabetTree_isProofTree {I : InferenceSystem U} (t : CITree U) :
    t.toAlphabetTree.IsProofTree I ↔ t.IsProofTree I := by
  rw [t.toAlphabetTree_isChildrenInjective.isProofTree_iff_canonicalOfCI,
    AlphabetTree.canonicalOfCI_toAlphabetTree]

end ProofTrees

/-! ### Inductive, coinductive, and coaxiom proof-tree semantics -/

section InductiveCoinductiveProofTrees

variable {U : Type*}

/-- A judgement `j` belongs to the inductive interpretation `I.ind` iff it has a well-founded
proof tree in `I`. -/
theorem mem_ind_iff_exists_wf_proofTree (I : InferenceSystem U) (j : U) :
    j ∈ I.ind ↔ ∃ t : CITree U, t.IsProofTree I ∧ t.IsWellFounded ∧ t.root = j := by
  classical
  constructor
  · intro hj
    let S : Set U := { c : U | ∃ t : CITree U, t.IsProofTree I ∧ t.IsWellFounded ∧ t.root = c }
    have hclosed : I.IsClosed S := by
      rintro c ⟨r, hrI, hprem, rfl⟩
      let f : U → CITree U := fun p =>
        if hp : p ∈ r.premises then Classical.choose (hprem hp) else ⟨p, default⟩
      have hf_spec : ∀ p ∈ r.premises,
          (f p).IsProofTree I ∧ (f p).IsWellFounded ∧ (f p).root = p := fun p hp => by
        dsimp [f]; split_ifs; exact Classical.choose_spec (hprem hp)
      have hf_root : ∀ p ∈ r.premises, (f p).root = p := fun p hp => (hf_spec p hp).2.2
      let T : Set (CITree U) := f '' r.premises
      have hinj : Set.InjOn CITree.root T := CITree.injOn_root_image hf_root
      refine ⟨CITree.ruleStack r.conclusion T, ?_, ?_, rfl⟩
      · refine CITree.ruleStack_isProofTree hinj ?_ ?_
        · rwa [CITree.image_root_image hf_root]
        · rintro _ ⟨p, hp, rfl⟩; exact (hf_spec p hp).1
      · refine (CITree.ruleStack_isWellFounded_iff hinj).mpr ?_
        rintro _ ⟨p, hp, rfl⟩; exact (hf_spec p hp).2.1
    exact InferenceSystem.ind_principle hclosed hj
  · rintro ⟨t, ht, hwf, rfl⟩
    by_contra hnot
    let Node := { α : List U // α ∈ t.paths ∧ t.nodeLabel α ∉ I.ind }
    have next_exists (s : Node) : ∃ a ∈ t.children s.1, a ∉ I.ind := by
      by_contra hall
      push Not at hall
      have hrule : ⟨t.children s.1, t.nodeLabel s.1⟩ ∈ I := ht.rule_mem s.2.1
      exact s.2.2 (I.isClosed_ind ⟨⟨t.children s.1, t.nodeLabel s.1⟩, hrule, hall, rfl⟩)
    let step (s : Node) : Node :=
      ⟨s.1 ++ [Classical.choose (next_exists s)], (Classical.choose_spec (next_exists s)).1,
        by simpa using (Classical.choose_spec (next_exists s)).2⟩
    let seq : ℕ → Node := Nat.rec ⟨[], t.paths.root_mem, hnot⟩ fun _ s => step s
    let f : ℕ → U := fun n => Classical.choose (next_exists (seq n))
    have hseq_eq : ∀ n : ℕ, List.ofFn (fun i : Fin n => f i) = (seq n).1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.ofFn_succ', List.concat_eq_append, ih]
    rw [CITree.isWellFounded_def, TreeLanguage.isWellFounded_iff_forall_exists_notMem] at hwf
    obtain ⟨n, hn⟩ := hwf f
    exact hn ((hseq_eq n).symm ▸ (seq n).2.1)

/-- **Lemma 4.5** (`proof-trees.tex:41-43`): for any `I`-consistent set `S` and any `j ∈ S`,
there exists a proof tree for `j` in `I` whose nodes are all labelled in `S`. -/
theorem exists_proofTree_of_isConsistent {I : InferenceSystem U} {S : Set U}
    (hS : I.IsConsistent S) {j : U} (hj : j ∈ S) :
    ∃ t : CITree U, t.IsProofTree I ∧ t.root = j ∧ ∀ α ∈ t.paths, t.nodeLabel α ∈ S := by
  classical
  have hrule_ex : ∀ v : S, ∃ r ∈ I, r.premises ⊆ S ∧ r.conclusion = v.1 := fun v => hS v.2
  let rule : S → InferenceRule U := fun v => Classical.choose (hrule_ex v)
  have hrule_mem (v : S) : rule v ∈ I := (Classical.choose_spec (hrule_ex v)).1
  have hrule_prem (v : S) : (rule v).premises ⊆ S := (Classical.choose_spec (hrule_ex v)).2.1
  have hrule_conc (v : S) : (rule v).conclusion = v.1 := (Classical.choose_spec (hrule_ex v)).2.2
  let G : _root_.Digraph S := Digraph.ofAdjSet fun v => { u : S | u.1 ∈ (rule v).premises }
  let p : CITree S := Digraph.pathTree G ⟨j, hj⟩
  refine ⟨p.map Subtype.val, ?_, rfl, ?_⟩
  · intro β hβ
    obtain ⟨α, hα, rfl⟩ := (CITree.mem_paths_map Subtype.val p β).mp hβ
    rw [CITree.children_map Subtype.coe_injective, CITree.nodeLabel_map,
      Digraph.children_pathTree G hα]
    let v : S := p.nodeLabel α
    have himg : Subtype.val '' Digraph.adjSet G v = (rule v).premises := by
      ext u
      simp only [Set.mem_image, Digraph.mem_adjSet, Digraph.adj_ofAdjSet, G,
        Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, hu⟩ => hu, fun hu => ⟨hrule_prem v hu, hu⟩⟩
    change ⟨Subtype.val '' Digraph.adjSet G v, v.1⟩ ∈ I
    rw [himg, ← hrule_conc v]
    exact hrule_mem v
  · intro β hβ
    obtain ⟨α, _, rfl⟩ := (CITree.mem_paths_map Subtype.val p β).mp hβ
    rw [CITree.nodeLabel_map]
    exact (p.nodeLabel α).2

/-- **Theorem 4.6** (`proof-trees.tex:65-72`): a judgement `j` belongs to
`Order.interiorFixedPoint (InferenceSystem.op I) β` iff it has a proof tree in `I` whose nodes
are all labelled in `β`. -/
theorem mem_interiorFixedPoint_op_iff_exists_proofTree (I : InferenceSystem U) (β : Set U)
    (j : U) :
    j ∈ Order.interiorFixedPoint (InferenceSystem.op I) β ↔
      ∃ t : CITree U, t.IsProofTree I ∧ t.root = j ∧ ∀ α ∈ t.paths, t.nodeLabel α ∈ β := by
  constructor
  · intro hj
    have hcons : I.IsConsistent (Order.interiorFixedPoint (InferenceSystem.op I) β) :=
      le_interiorFixedPoint_postFixed (InferenceSystem.monotone_op I) β
    obtain ⟨t, ht, hroot, hlab⟩ := exists_proofTree_of_isConsistent hcons hj
    exact ⟨t, ht, hroot, fun α hα => Order.interiorFixedPoint_le _ β (hlab α hα)⟩
  · rintro ⟨t, ht, rfl, hlab⟩
    let S : Set U :=
      { c : U | ∃ s : CITree U, s.IsProofTree I ∧ s.root = c ∧ ∀ α ∈ s.paths, s.nodeLabel α ∈ β }
    have hS_sub : S ⊆ β := fun _ ⟨s, _, hroot, hs_lab⟩ => hroot ▸ hs_lab [] s.paths.root_mem
    have hS_cons : I.IsConsistent S := by
      intro c hc
      rcases hc with ⟨s, hs, rfl, hs_lab⟩
      refine ⟨⟨s.children [], s.root⟩, hs.root_rule_mem, fun a ha => ?_, rfl⟩
      have ha' : [a] ∈ s.paths := ha
      refine ⟨s.subtree [a] ha', hs.subtree [a] ha', by simp, fun γ hγ => ?_⟩
      rw [CITree.nodeLabel_subtree]
      exact hs_lab ([a] ++ γ) (by simpa [CITree.paths_subtree] using hγ)
    exact coindPrinciple hS_cons hS_sub ⟨t, ht, rfl, hlab⟩

/-- A judgement `j` belongs to `I.coind` iff it has a proof tree in `I`. -/
theorem mem_coind_iff_exists_proofTree (I : InferenceSystem U) (j : U) :
    j ∈ I.coind ↔ ∃ t : CITree U, t.IsProofTree I ∧ t.root = j := by
  have hcoind : I.coind = Order.interiorFixedPoint (InferenceSystem.op I) Set.univ := by
    rw [InferenceSystem.interiorFixedPoint_op_eq_coind_restrictTo,
      InferenceSystem.restrictTo_univ]
  rw [hcoind, mem_interiorFixedPoint_op_iff_exists_proofTree]
  simp

/-- **Corollary 4.7** (`proof-trees.tex:92-99`): first proof-theoretic characterization of
`I.gen γ`: `j ∈ I.gen γ` iff `j` has a proof tree in `I` whose every node has a well-founded
proof tree in `I.extendWith γ`. -/
theorem mem_gen_iff_exists_proofTree_wf (I : InferenceSystem U) (γ : Set U) (j : U) :
    j ∈ I.gen γ ↔
      ∃ t : CITree U, t.IsProofTree I ∧ t.root = j ∧
        ∀ α ∈ t.paths,
          ∃ t' : CITree U, t'.IsProofTree (I.extendWith γ) ∧ t'.IsWellFounded ∧
            t'.root = t.nodeLabel α := by
  have hgen : I.gen γ = Order.interiorFixedPoint (InferenceSystem.op I) (I.extendWith γ).ind := by
    rw [InferenceSystem.gen_def, InferenceSystem.interiorFixedPoint_op_eq_coind_restrictTo]
  rw [hgen, mem_interiorFixedPoint_op_iff_exists_proofTree]
  simp_rw [mem_ind_iff_exists_wf_proofTree (I.extendWith γ)]

/-- Proof-theoretic characterization of corules: `j ∈ I.genCorules J` iff `j` has a proof tree in
`I` whose every node has a well-founded proof tree in `I ∪ J`. -/
theorem mem_genCorules_iff_exists_proofTree_wf (I J : InferenceSystem U) (j : U) :
    j ∈ I.genCorules J ↔
      ∃ t : CITree U, t.IsProofTree I ∧ t.root = j ∧
        ∀ α ∈ t.paths,
          ∃ t' : CITree U, t'.IsProofTree (I ∪ J) ∧ t'.IsWellFounded ∧
            t'.root = t.nodeLabel α := by
  have hgen : I.genCorules J = Order.interiorFixedPoint (InferenceSystem.op I) (I ∪ J).ind := by
    rw [InferenceSystem.genCorules_def, InferenceSystem.interiorFixedPoint_op_eq_coind_restrictTo]
  rw [hgen, mem_interiorFixedPoint_op_iff_exists_proofTree]
  simp_rw [mem_ind_iff_exists_wf_proofTree (I ∪ J)]

end InductiveCoinductiveProofTrees

/-! ### Approximated proof trees -/

section ApproximatedProofTrees

variable {U : Type*}

/-- **Definition 4.8** (`proof-trees.tex:109-117`, generalized to corules per `corules.tex:43`):
approximated proof trees of level `n` in `(I, J)`: at level `0`, well-founded proof trees in
`I ∪ J`; at level `n + 1`, rule stackings of a rule in `I` over level-`n` approximated proof
trees. -/
@[expose] def IsApproxProofTreeCorules (I J : InferenceSystem U) : ℕ → CITree U → Prop
  | 0, t => t.IsProofTree (I ∪ J) ∧ t.IsWellFounded
  | n + 1, t =>
    ∃ r ∈ I, ∃ T : Set (CITree U),
      Set.InjOn CITree.root T ∧ CITree.root '' T = r.premises ∧
        (∀ s ∈ T, IsApproxProofTreeCorules I J n s) ∧ t = CITree.ruleStack r.conclusion T

/-- Level-`0` characterization of `IsApproxProofTreeCorules`. -/
theorem isApproxProofTreeCorules_zero (I J : InferenceSystem U) (t : CITree U) :
    IsApproxProofTreeCorules I J 0 t ↔ t.IsProofTree (I ∪ J) ∧ t.IsWellFounded := by rfl

/-- Successor-level characterization of `IsApproxProofTreeCorules`. -/
theorem isApproxProofTreeCorules_succ (I J : InferenceSystem U) (n : ℕ) (t : CITree U) :
    IsApproxProofTreeCorules I J (n + 1) t ↔
      ∃ r ∈ I, ∃ T : Set (CITree U),
        Set.InjOn CITree.root T ∧ CITree.root '' T = r.premises ∧
          (∀ s ∈ T, IsApproxProofTreeCorules I J n s) ∧ t = CITree.ruleStack r.conclusion T := by
  cases t; rfl

/-- Indexed-family characterization of the successor level of `IsApproxProofTreeCorules`. -/
theorem isApproxProofTreeCorules_succ_iff_exists_fun (I J : InferenceSystem U) (n : ℕ)
    (t : CITree U) :
    IsApproxProofTreeCorules I J (n + 1) t ↔
      ∃ r ∈ I, ∃ f : U → CITree U,
        (∀ j ∈ r.premises, IsApproxProofTreeCorules I J n (f j) ∧ (f j).root = j) ∧
          t = CITree.ruleStack r.conclusion (f '' r.premises) := by
  classical
  constructor
  · rintro ⟨r, hr, T, hinj, hroot, hsub, rfl⟩
    have hex : ∀ j ∈ r.premises, ∃ s ∈ T, s.root = j := fun j hj => by rw [← hroot] at hj; exact hj
    let f : U → CITree U := fun j =>
      if hj : j ∈ r.premises then Classical.choose (hex j hj) else ⟨j, default⟩
    have hf_spec : ∀ j ∈ r.premises, f j ∈ T ∧ (f j).root = j := fun j hj => by
      dsimp [f]; split_ifs; exact Classical.choose_spec (hex j hj)
    have hT_eq : f '' r.premises = T := by
      ext s
      simp only [Set.mem_image]
      refine ⟨fun ⟨j, hj, h⟩ => h ▸ (hf_spec j hj).1, fun hs => ?_⟩
      have hj : s.root ∈ r.premises := hroot ▸ ⟨s, hs, rfl⟩
      exact ⟨s.root, hj, hinj (hf_spec s.root hj).1 hs (hf_spec s.root hj).2⟩
    refine ⟨r, hr, f, fun j hj => ⟨hsub (f j) (hf_spec j hj).1, (hf_spec j hj).2⟩, ?_⟩
    rw [hT_eq]
  · rintro ⟨r, hr, f, hf, rfl⟩
    refine ⟨r, hr, f '' r.premises, CITree.injOn_root_image fun j hj => (hf j hj).2,
      CITree.image_root_image fun j hj => (hf j hj).2, ?_, rfl⟩
    rintro _ ⟨j, hj, rfl⟩; exact (hf j hj).1

/-- Explicit node-level characterization of `IsApproxProofTreeCorules`: well-founded proof tree in
`I ∪ J` using only rules from `I` at depths strictly below `n`. -/
theorem isApproxProofTreeCorules_iff (I J : InferenceSystem U) (n : ℕ) (t : CITree U) :
    IsApproxProofTreeCorules I J n t ↔
      t.IsProofTree (I ∪ J) ∧ t.IsWellFounded ∧
        ∀ α ∈ t.paths, α.length < n → ⟨t.children α, t.nodeLabel α⟩ ∈ I := by
  classical
  induction n generalizing t with
  | zero => simp [isApproxProofTreeCorules_zero]
  | succ n ih =>
    constructor
    · rintro ⟨r, hr, T, hinj, hroot, hsub, rfl⟩
      have hsub_ih : ∀ s ∈ T, s.IsProofTree (I ∪ J) ∧ s.IsWellFounded ∧
          ∀ β ∈ s.paths, β.length < n → ⟨s.children β, s.nodeLabel β⟩ ∈ I :=
        fun s hs => (ih s).mp (hsub s hs)
      refine ⟨?_, ?_, ?_⟩
      · refine CITree.ruleStack_isProofTree hinj ?_ fun s hs => (hsub_ih s hs).1
        rw [hroot]; exact Set.mem_union_left J hr
      · exact (CITree.ruleStack_isWellFounded_iff hinj).mpr fun s hs => (hsub_ih s hs).2.1
      · intro α hα hlen
        cases α with
        | nil => simpa [CITree.children_ruleStack_nil, CITree.root_ruleStack, hroot] using hr
        | cons a β =>
          obtain ⟨s, hs, rfl, hβ⟩ := CITree.mem_paths_ruleStack_cons.mp hα
          rw [CITree.children_ruleStack_cons hinj hs, CITree.nodeLabel_ruleStack_cons]
          exact (hsub_ih s hs).2.2 β hβ (Nat.succ_lt_succ_iff.mp hlen)
    · rintro ⟨hpt, hwf, hlt⟩
      refine ⟨⟨t.children [], t.root⟩, hlt [] t.paths.root_mem (Nat.zero_lt_succ n),
        t.directSubtrees, ?_, t.root_image_directSubtrees, ?_, t.eq_ruleStack_directSubtrees⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ heq
        simp only [CITree.root_subtree, CITree.nodeLabel_singleton] at heq
        exact heq ▸ rfl
      · rintro s ⟨a, ha, rfl⟩
        refine (ih _).mpr ⟨hpt.subtree [a] ha, hwf.subtree [a] ha, fun β hβ hlen => ?_⟩
        rw [CITree.children_subtree, CITree.nodeLabel_subtree]
        exact hlt ([a] ++ β) (by simpa [CITree.paths_subtree] using hβ) (by simpa using hlen)

/-- Every approximated proof tree for `(I, J)` is a proof tree in `I ∪ J`. -/
theorem isApproxProofTreeCorules_isProofTree_union {I J : InferenceSystem U} {n : ℕ} {t : CITree U}
    (ht : IsApproxProofTreeCorules I J n t) : t.IsProofTree (I ∪ J) :=
  ((isApproxProofTreeCorules_iff I J n t).mp ht).1

/-- Every approximated proof tree for `(I, J)` is well-founded. -/
theorem isApproxProofTreeCorules_isWellFounded {I J : InferenceSystem U} {n : ℕ} {t : CITree U}
    (ht : IsApproxProofTreeCorules I J n t) : t.IsWellFounded :=
  ((isApproxProofTreeCorules_iff I J n t).mp ht).2.1

/-- In an approximated proof tree of level `n` for `(I, J)`, every node of depth `< n` uses a
rule in `I`. -/
theorem isApproxProofTreeCorules_rule_lt {I J : InferenceSystem U} {n : ℕ} {t : CITree U}
    (ht : IsApproxProofTreeCorules I J n t) {α : List U} (hα : α ∈ t.paths) (hlen : α.length < n) :
    ⟨t.children α, t.nodeLabel α⟩ ∈ I :=
  ((isApproxProofTreeCorules_iff I J n t).mp ht).2.2 α hα hlen

/-- Downward monotonicity of `IsApproxProofTreeCorules` in the approximation level. -/
theorem IsApproxProofTreeCorules.mono {I J : InferenceSystem U} {k n : ℕ} (hk : k ≤ n)
    {t : CITree U} (ht : IsApproxProofTreeCorules I J n t) : IsApproxProofTreeCorules I J k t :=
  (isApproxProofTreeCorules_iff I J k t).mpr
    ⟨isApproxProofTreeCorules_isProofTree_union ht, isApproxProofTreeCorules_isWellFounded ht,
      fun _ hα hlen => isApproxProofTreeCorules_rule_lt ht hα (lt_of_lt_of_le hlen hk)⟩

/-- **Proposition 4.9** (`proof-trees.tex:127-129`, corules form): if `t` has level `n` and
`α ∈ t.paths` has `α.length ≤ n`, then `t.subtree α hα` has level `n - α.length`. -/
theorem IsApproxProofTreeCorules.subtree {I J : InferenceSystem U} {n : ℕ} {t : CITree U}
    (ht : IsApproxProofTreeCorules I J n t) (α : List U) (hα : α ∈ t.paths)
    (hle : α.length ≤ n) : IsApproxProofTreeCorules I J (n - α.length) (t.subtree α hα) := by
  refine (isApproxProofTreeCorules_iff I J (n - α.length) (t.subtree α hα)).mpr
    ⟨(isApproxProofTreeCorules_isProofTree_union ht).subtree α hα,
      (isApproxProofTreeCorules_isWellFounded ht).subtree α hα, fun β hβ hlen => ?_⟩
  rw [CITree.children_subtree, CITree.nodeLabel_subtree]
  have hlt : (α ++ β).length < n := by rw [List.length_append]; omega
  exact isApproxProofTreeCorules_rule_lt ht (by simpa [CITree.paths_subtree] using hβ) hlt

/-- **Definition 4.8** (`proof-trees.tex:109-117`): approximated proof trees of level `n` in an
inference system with coaxioms `(I, γ)`. -/
@[expose] def IsApproxProofTree (I : InferenceSystem U) (γ : Set U) : ℕ → CITree U → Prop :=
  IsApproxProofTreeCorules I (InferenceRule.axiom '' γ)

/-- Connection between `IsApproxProofTree` and `IsApproxProofTreeCorules`. -/
theorem isApproxProofTree_def_corules (I : InferenceSystem U) (γ : Set U) :
    IsApproxProofTree I γ = IsApproxProofTreeCorules I (InferenceRule.axiom '' γ) := by rfl

/-- Level-`0` characterization of `IsApproxProofTree`. -/
theorem isApproxProofTree_zero (I : InferenceSystem U) (γ : Set U) (t : CITree U) :
    IsApproxProofTree I γ 0 t ↔ t.IsProofTree (I.extendWith γ) ∧ t.IsWellFounded := by rfl

/-- Successor-level characterization of `IsApproxProofTree`. -/
theorem isApproxProofTree_succ (I : InferenceSystem U) (γ : Set U) (n : ℕ) (t : CITree U) :
    IsApproxProofTree I γ (n + 1) t ↔
      ∃ r ∈ I, ∃ T : Set (CITree U),
        Set.InjOn CITree.root T ∧ CITree.root '' T = r.premises ∧
          (∀ s ∈ T, IsApproxProofTree I γ n s) ∧ t = CITree.ruleStack r.conclusion T := by rfl

/-- Indexed-family characterization of the successor level of `IsApproxProofTree`. -/
theorem isApproxProofTree_succ_iff_exists_fun (I : InferenceSystem U) (γ : Set U) (n : ℕ)
    (t : CITree U) :
    IsApproxProofTree I γ (n + 1) t ↔
      ∃ r ∈ I, ∃ f : U → CITree U,
        (∀ j ∈ r.premises, IsApproxProofTree I γ n (f j) ∧ (f j).root = j) ∧
          t = CITree.ruleStack r.conclusion (f '' r.premises) :=
  isApproxProofTreeCorules_succ_iff_exists_fun I (InferenceRule.axiom '' γ) n t

/-- Explicit node-level characterization of `IsApproxProofTree`. -/
theorem isApproxProofTree_iff (I : InferenceSystem U) (γ : Set U) (n : ℕ) (t : CITree U) :
    IsApproxProofTree I γ n t ↔
      t.IsProofTree (I.extendWith γ) ∧ t.IsWellFounded ∧
        ∀ α ∈ t.paths, α.length < n → ⟨t.children α, t.nodeLabel α⟩ ∈ I :=
  isApproxProofTreeCorules_iff I (InferenceRule.axiom '' γ) n t

/-- Every approximated proof tree in `(I, γ)` is a proof tree in `I.extendWith γ`. -/
theorem isApproxProofTree_isProofTree_extendWith {I : InferenceSystem U} {γ : Set U} {n : ℕ}
    {t : CITree U} (ht : IsApproxProofTree I γ n t) : t.IsProofTree (I.extendWith γ) :=
  isApproxProofTreeCorules_isProofTree_union ht

/-- Every approximated proof tree in `(I, γ)` is well-founded. -/
theorem isApproxProofTree_isWellFounded {I : InferenceSystem U} {γ : Set U} {n : ℕ}
    {t : CITree U} (ht : IsApproxProofTree I γ n t) : t.IsWellFounded :=
  isApproxProofTreeCorules_isWellFounded ht

/-- In an approximated proof tree of level `n` in `(I, γ)`, every node at depth `< n` uses a rule
in `I`. -/
theorem isApproxProofTree_rule_lt {I : InferenceSystem U} {γ : Set U} {n : ℕ} {t : CITree U}
    (ht : IsApproxProofTree I γ n t) {α : List U} (hα : α ∈ t.paths) (hlen : α.length < n) :
    ⟨t.children α, t.nodeLabel α⟩ ∈ I :=
  isApproxProofTreeCorules_rule_lt ht hα hlen

/-- Downward monotonicity of `IsApproxProofTree` in the approximation level. -/
theorem IsApproxProofTree.mono {I : InferenceSystem U} {γ : Set U} {k n : ℕ} (hk : k ≤ n)
    {t : CITree U} (ht : IsApproxProofTree I γ n t) : IsApproxProofTree I γ k t :=
  IsApproxProofTreeCorules.mono hk ht

/-- **Proposition 4.9** (`proof-trees.tex:127-129`): if `t` has level `n`, `α ∈ t.paths`, and
`α.length ≤ n`, then `t.subtree α hα` has level `n - α.length`. -/
theorem IsApproxProofTree.subtree {I : InferenceSystem U} {γ : Set U} {n : ℕ} {t : CITree U}
    (ht : IsApproxProofTree I γ n t) (α : List U) (hα : α ∈ t.paths) (hle : α.length ≤ n) :
    IsApproxProofTree I γ (n - α.length) (t.subtree α hα) :=
  IsApproxProofTreeCorules.subtree ht α hα hle

/-- Iterative characterization for corules: `j ∈ (op I)^[n] (I ∪ J).ind` iff `j` has an
approximated proof tree of level `n` for `(I, J)`. -/
theorem mem_iterate_op_ind_union_iff_exists_approxProofTreeCorules
    (I J : InferenceSystem U) (n : ℕ) (j : U) :
    j ∈ (InferenceSystem.op I)^[n] (I ∪ J).ind ↔
      ∃ t : CITree U, IsApproxProofTreeCorules I J n t ∧ t.root = j := by
  classical
  induction n generalizing j with
  | zero =>
    rw [Function.iterate_zero_apply, mem_ind_iff_exists_wf_proofTree]
    simp only [isApproxProofTreeCorules_zero, and_assoc]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · rintro ⟨r, hr, hprem, rfl⟩
      have hex : ∀ p ∈ r.premises, ∃ t : CITree U, IsApproxProofTreeCorules I J n t ∧ t.root = p :=
        fun p hp => (ih p).mp (hprem hp)
      let f : U → CITree U := fun p =>
        if hp : p ∈ r.premises then Classical.choose (hex p hp) else ⟨p, default⟩
      have hf_spec : ∀ p ∈ r.premises, IsApproxProofTreeCorules I J n (f p) ∧ (f p).root = p :=
        fun p hp => by dsimp [f]; split_ifs; exact Classical.choose_spec (hex p hp)
      refine ⟨CITree.ruleStack r.conclusion (f '' r.premises), ?_, rfl⟩
      exact (isApproxProofTreeCorules_succ_iff_exists_fun I J n _).mpr ⟨r, hr, f, hf_spec, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨r, hr, T, _, hroot, hsub, rfl⟩ := ht
      refine ⟨r, hr, fun p hp => ?_, rfl⟩
      obtain ⟨s, hs, rfl⟩ : p ∈ CITree.root '' T := hroot ▸ hp
      exact (ih s.root).mpr ⟨s, hsub s hs, rfl⟩

/-- **Theorem 4.10** (`proof-trees.tex:139-146`): `j ∈ (op I)^[n] (I.extendWith γ).ind` iff `j`
has an approximated proof tree of level `n` in `(I, γ)`. -/
theorem mem_iterate_op_ind_extendWith_iff_exists_approxProofTree
    (I : InferenceSystem U) (γ : Set U) (n : ℕ) (j : U) :
    j ∈ (InferenceSystem.op I)^[n] (I.extendWith γ).ind ↔
      ∃ t : CITree U, IsApproxProofTree I γ n t ∧ t.root = j :=
  mem_iterate_op_ind_union_iff_exists_approxProofTreeCorules I (InferenceRule.axiom '' γ) n j

/-- **Theorem 4.10** (`proof-trees.tex:139-146`): equivalence between membership in
`(op I)^[n] (Order.closureFixedPoint (op I) γ)` and existence of an approximated proof tree of
level `n` in `(I, γ)`. -/
theorem mem_iterate_op_closureFixedPoint_iff_exists_approxProofTree
    (I : InferenceSystem U) (γ : Set U) (n : ℕ) (j : U) :
    j ∈ (InferenceSystem.op I)^[n] (Order.closureFixedPoint (InferenceSystem.op I) γ) ↔
      ∃ t : CITree U, IsApproxProofTree I γ n t ∧ t.root = j := by
  rw [InferenceSystem.closureFixedPoint_op_eq_ind_extendWith]
  exact mem_iterate_op_ind_extendWith_iff_exists_approxProofTree I γ n j

/-- Proof-theoretic characterization of `I.genCorules J` via approximated proof trees at all
levels. -/
theorem mem_genCorules_iff_exists_proofTree_forall_approxProofTreeCorules
    (I J : InferenceSystem U) (j : U) :
    j ∈ I.genCorules J ↔
      ∃ t : CITree U, t.IsProofTree I ∧ t.root = j ∧
        ∀ α ∈ t.paths, ∀ n : ℕ,
          ∃ t' : CITree U, IsApproxProofTreeCorules I J n t' ∧ t'.root = t.nodeLabel α := by
  have hpre : InferenceSystem.op I (I ∪ J).ind ≤ (I ∪ J).ind :=
    (InferenceSystem.op_mono_system Set.subset_union_left (I ∪ J).ind).trans
      (InferenceSystem.isClosed_ind (I ∪ J))
  have hgen : I.genCorules J =
      Order.interiorFixedPoint (InferenceSystem.op I)
        (⋂ n : ℕ, (InferenceSystem.op I)^[n] (I ∪ J).ind) := by
    rw [InferenceSystem.genCorules_def, ← InferenceSystem.interiorFixedPoint_op_eq_coind_restrictTo,
      ← Set.iInf_eq_iInter,
      interiorFixedPoint_iInf_iterate_eq (InferenceSystem.monotone_op I) hpre]
  rw [hgen, mem_interiorFixedPoint_op_iff_exists_proofTree]
  simp_rw [Set.mem_iInter, mem_iterate_op_ind_union_iff_exists_approxProofTreeCorules]

/-- Under downward continuity of `op I`, `j ∈ I.genCorules J` iff `j` has an approximated proof
tree of level `n` for `(I, J)` at every `n : ℕ`. -/
theorem mem_genCorules_iff_forall_approxProofTreeCorules_of_downwardContinuous
    {I : InferenceSystem U} (hcont : IsDownwardContinuous (InferenceSystem.op I))
    (J : InferenceSystem U) (j : U) :
    j ∈ I.genCorules J ↔
      ∀ n : ℕ, ∃ t : CITree U, IsApproxProofTreeCorules I J n t ∧ t.root = j := by
  rw [InferenceSystem.genCorules_eq_iInter_iterate hcont J, Set.mem_iInter]
  simp_rw [mem_iterate_op_ind_union_iff_exists_approxProofTreeCorules]

/-- If every judgement is the conclusion of only finitely many rules in `I`, then
`j ∈ I.genCorules J` iff `j` has an approximated proof tree of level `n` for `(I, J)` at every
`n : ℕ`. -/
theorem mem_genCorules_iff_forall_approxProofTreeCorules_of_finite
    {I : InferenceSystem U} (hfin : ∀ c : U, { r ∈ I | r.conclusion = c }.Finite)
    (J : InferenceSystem U) (j : U) :
    j ∈ I.genCorules J ↔
      ∀ n : ℕ, ∃ t : CITree U, IsApproxProofTreeCorules I J n t ∧ t.root = j :=
  mem_genCorules_iff_forall_approxProofTreeCorules_of_downwardContinuous
    (InferenceSystem.isDownwardContinuous_op hfin) J j

/-- **Corollary 4.11** (`proof-trees.tex:173-180`): second proof-theoretic characterization of
`I.gen γ`: `j ∈ I.gen γ` iff `j` has a proof tree in `I` whose every node has an approximated
proof tree of level `n` for all `n : ℕ`. -/
theorem mem_gen_iff_exists_proofTree_forall_approxProofTree
    (I : InferenceSystem U) (γ : Set U) (j : U) :
    j ∈ I.gen γ ↔
      ∃ t : CITree U, t.IsProofTree I ∧ t.root = j ∧
        ∀ α ∈ t.paths, ∀ n : ℕ,
          ∃ t' : CITree U, IsApproxProofTree I γ n t' ∧ t'.root = t.nodeLabel α := by
  rw [← InferenceSystem.genCorules_axioms_eq_gen]
  exact mem_genCorules_iff_exists_proofTree_forall_approxProofTreeCorules I
    (InferenceRule.axiom '' γ) j

/-- **Corollary 4.12** (`proof-trees.tex:188-195`): under downward continuity of `op I`,
`j ∈ I.gen γ` iff `j` has an approximated proof tree of level `n` in `(I, γ)` for every
`n : ℕ`. -/
theorem mem_gen_iff_forall_approxProofTree_of_downwardContinuous
    {I : InferenceSystem U} (hcont : IsDownwardContinuous (InferenceSystem.op I))
    (γ : Set U) (j : U) :
    j ∈ I.gen γ ↔ ∀ n : ℕ, ∃ t : CITree U, IsApproxProofTree I γ n t ∧ t.root = j := by
  rw [InferenceSystem.gen_eq_iInter_iterate hcont γ, Set.mem_iInter]
  simp_rw [mem_iterate_op_ind_extendWith_iff_exists_approxProofTree]

/-- **Corollary 4.12** (`proof-trees.tex:188-195`, finiteness criterion): if every judgement is
the conclusion of only finitely many rules in `I`, then `j ∈ I.gen γ` iff `j` has an
approximated proof tree of level `n` in `(I, γ)` for every `n : ℕ`. -/
theorem mem_gen_iff_forall_approxProofTree_of_finite
    {I : InferenceSystem U} (hfin : ∀ c : U, { r ∈ I | r.conclusion = c }.Finite)
    (γ : Set U) (j : U) :
    j ∈ I.gen γ ↔ ∀ n : ℕ, ∃ t : CITree U, IsApproxProofTree I γ n t ∧ t.root = j :=
  mem_gen_iff_forall_approxProofTree_of_downwardContinuous
    (InferenceSystem.isDownwardContinuous_op hfin) γ j

end ApproximatedProofTrees

/-! ### Approximating proof sequences and bounded inference systems -/

section ApproximatingSequences

variable {U : Type*}

/-- **Definition 4.16 (1)** (`proof-trees.tex:338-344`): a sequence `(t n)` of `CITree U` is an
**approximating proof sequence** for `j` in `(I, γ)` when every `t n` is an approximated proof
tree of level `n` rooted at `j` and satisfies `(t n).ApproxLe n (t (n + 1))`. -/
def IsApproxSeq (I : InferenceSystem U) (γ : Set U) (j : U) (t : ℕ → CITree U) : Prop :=
  ∀ n : ℕ, IsApproxProofTree I γ n (t n) ∧ (t n).root = j ∧ (t n).ApproxLe n (t (n + 1))

/-- Unfolding lemma for `IsApproxSeq`. -/
theorem isApproxSeq_def (I : InferenceSystem U) (γ : Set U) (j : U) (t : ℕ → CITree U) :
    IsApproxSeq I γ j t ↔
      ∀ n : ℕ, IsApproxProofTree I γ n (t n) ∧ (t n).root = j ∧ (t n).ApproxLe n (t (n + 1)) :=
  Iff.rfl

/-- Each stage `t n` in an approximating proof sequence is an approximated proof tree of level `n`.
-/
theorem IsApproxSeq.isApproxProofTree {I : InferenceSystem U} {γ : Set U} {j : U}
    {t : ℕ → CITree U} (ht : IsApproxSeq I γ j t) (n : ℕ) : IsApproxProofTree I γ n (t n) :=
  (ht n).1

/-- Each stage `t n` in an approximating proof sequence has root `j`. -/
theorem IsApproxSeq.root_eq {I : InferenceSystem U} {γ : Set U} {j : U} {t : ℕ → CITree U}
    (ht : IsApproxSeq I γ j t) (n : ℕ) : (t n).root = j := (ht n).2.1

/-- Each step in an approximating proof sequence satisfies `(t n).ApproxLe n (t (n + 1))`. -/
theorem IsApproxSeq.approxLe {I : InferenceSystem U} {γ : Set U} {j : U} {t : ℕ → CITree U}
    (ht : IsApproxSeq I γ j t) (n : ℕ) : (t n).ApproxLe n (t (n + 1)) := (ht n).2.2

/-- The limit tree `CITree.limSeq t` of an approximating proof sequence for `j` is rooted at `j`. -/
theorem IsApproxSeq.limSeq_root {I : InferenceSystem U} {γ : Set U} {j : U} {t : ℕ → CITree U}
    (ht : IsApproxSeq I γ j t) : (CITree.limSeq t).root = j := ht.root_eq 0

/-- **Definition 4.16 (2)** (`proof-trees.tex:338-344`): a sequence `(t n)` of `CITree U` is a
**strongly approximating proof sequence** for `j` in `(I, γ)` when every `t n` is an approximated
proof tree of level `n` rooted at `j` and satisfies `(t n).ApproxEq n (t (n + 1))`. -/
def IsStrongApproxSeq (I : InferenceSystem U) (γ : Set U) (j : U) (t : ℕ → CITree U) : Prop :=
  ∀ n : ℕ, IsApproxProofTree I γ n (t n) ∧ (t n).root = j ∧ (t n).ApproxEq n (t (n + 1))

/-- Unfolding lemma for `IsStrongApproxSeq`. -/
theorem isStrongApproxSeq_def (I : InferenceSystem U) (γ : Set U) (j : U) (t : ℕ → CITree U) :
    IsStrongApproxSeq I γ j t ↔
      ∀ n : ℕ, IsApproxProofTree I γ n (t n) ∧ (t n).root = j ∧ (t n).ApproxEq n (t (n + 1)) :=
  Iff.rfl

/-- Each stage `t n` in a strongly approximating proof sequence is an approximated proof tree of
level `n`. -/
theorem IsStrongApproxSeq.isApproxProofTree {I : InferenceSystem U} {γ : Set U} {j : U}
    {t : ℕ → CITree U} (ht : IsStrongApproxSeq I γ j t) (n : ℕ) :
    IsApproxProofTree I γ n (t n) := (ht n).1

/-- Each stage `t n` in a strongly approximating proof sequence has root `j`. -/
theorem IsStrongApproxSeq.root_eq {I : InferenceSystem U} {γ : Set U} {j : U} {t : ℕ → CITree U}
    (ht : IsStrongApproxSeq I γ j t) (n : ℕ) : (t n).root = j := (ht n).2.1

/-- Each step in a strongly approximating proof sequence satisfies `(t n).ApproxEq n (t (n + 1))`.
-/
theorem IsStrongApproxSeq.approxEq {I : InferenceSystem U} {γ : Set U} {j : U} {t : ℕ → CITree U}
    (ht : IsStrongApproxSeq I γ j t) (n : ℕ) : (t n).ApproxEq n (t (n + 1)) := (ht n).2.2

/-- Every strongly approximating proof sequence is an approximating proof sequence. -/
theorem IsStrongApproxSeq.isApproxSeq {I : InferenceSystem U} {γ : Set U} {j : U}
    {t : ℕ → CITree U} (ht : IsStrongApproxSeq I γ j t) : IsApproxSeq I γ j t :=
  fun n => ⟨(ht n).1, (ht n).2.1, (ht n).2.2.1⟩

private theorem approxLe_of_le {t : ℕ → CITree U} (ht : ∀ n, (t n).ApproxLe n (t (n + 1)))
    {k m : ℕ} (hkm : k ≤ m) : (t k).ApproxLe k (t m) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => exact CITree.ApproxLe.refl k (t k)
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact ih.trans ((ht (k + d)).mono (Nat.le_add_right k d))

private theorem nodeLabel_eq_limSeq {I : InferenceSystem U} {γ : Set U} {j : U}
    {t : ℕ → CITree U} (ht : IsApproxSeq I γ j t) (n : ℕ) (α : List U) :
    (t n).nodeLabel α = (CITree.limSeq t).nodeLabel α := by
  cases α using List.reverseRecOn with
  | nil => simp [ht.root_eq n, ht.root_eq 0]
  | append_singleton α a => simp

/-- **Theorem 4.17** (`proof-trees.tex:353-361`): three-way equivalence characterizing `I.gen γ`
via strongly approximating proof sequences and approximating proof sequences whose limit tree is
a proof tree in `I`. -/
theorem mem_gen_tfae_approxSeq (I : InferenceSystem U) (γ : Set U) (j : U) :
    List.TFAE
      [j ∈ I.gen γ,
       ∃ t : ℕ → CITree U, IsStrongApproxSeq I γ j t,
       ∃ t : ℕ → CITree U, IsApproxSeq I γ j t ∧ (CITree.limSeq t).IsProofTree I] := by
  classical
  tfae_have 1 → 2 := by
    intro hj
    have hsub := InferenceSystem.gen_subset_ind_extendWith I γ
    have hcons := InferenceSystem.isConsistent_gen I γ
    have hwf_ex : ∀ c ∈ I.gen γ,
        ∃ s : CITree U, s.IsProofTree (I.extendWith γ) ∧ s.IsWellFounded ∧ s.root = c :=
      fun c hc => (mem_ind_iff_exists_wf_proofTree (I.extendWith γ) c).mp (hsub hc)
    let base : U → CITree U := fun c =>
      if hc : c ∈ I.gen γ then Classical.choose (hwf_ex c hc) else ⟨c, default⟩
    have hbase_spec : ∀ c ∈ I.gen γ, IsApproxProofTree I γ 0 (base c) ∧ (base c).root = c := by
      intro c hc
      dsimp [base]; split_ifs
      rw [isApproxProofTree_zero]
      exact ⟨⟨(Classical.choose_spec (hwf_ex c hc)).1, (Classical.choose_spec (hwf_ex c hc)).2.1⟩,
        (Classical.choose_spec (hwf_ex c hc)).2.2⟩
    have hrule_ex : ∀ c ∈ I.gen γ, ∃ r ∈ I, r.premises ⊆ I.gen γ ∧ r.conclusion = c :=
      fun c hc => hcons hc
    let rule : U → InferenceRule U := fun c =>
      if hc : c ∈ I.gen γ then Classical.choose (hrule_ex c hc) else InferenceRule.axiom c
    have hrule_mem : ∀ c ∈ I.gen γ, rule c ∈ I := fun c hc => by
      dsimp [rule]; split_ifs; exact (Classical.choose_spec (hrule_ex c hc)).1
    have hrule_prem : ∀ c ∈ I.gen γ, (rule c).premises ⊆ I.gen γ := fun c hc => by
      dsimp [rule]; split_ifs; exact (Classical.choose_spec (hrule_ex c hc)).2.1
    have hrule_conc : ∀ c ∈ I.gen γ, (rule c).conclusion = c := fun c hc => by
      dsimp [rule]; split_ifs; exact (Classical.choose_spec (hrule_ex c hc)).2.2
    let build : ℕ → U → CITree U :=
      Nat.rec base fun _ prev c => CITree.ruleStack c (prev '' (rule c).premises)
    have hbuild_root : ∀ n c, c ∈ I.gen γ → (build n c).root = c := fun n => by
      induction n with
      | zero => intro c hc; exact (hbase_spec c hc).2
      | succ n _ => intro c _; rfl
    have hbuild_approx : ∀ n c, c ∈ I.gen γ → IsApproxProofTree I γ n (build n c) := fun n => by
      induction n with
      | zero => intro c hc; exact (hbase_spec c hc).1
      | succ n ih =>
        intro c hc
        refine (isApproxProofTree_succ_iff_exists_fun I γ n _).mpr
          ⟨rule c, hrule_mem c hc, build n, fun p hp => ?_, ?_⟩
        · have hp_gen := hrule_prem c hc hp
          exact ⟨ih p hp_gen, hbuild_root n p hp_gen⟩
        · change CITree.ruleStack c (build n '' (rule c).premises) =
            CITree.ruleStack (rule c).conclusion (build n '' (rule c).premises)
          rw [hrule_conc c hc]
    have hbuild_eq : ∀ n c, c ∈ I.gen γ → (build n c).ApproxEq n (build (n + 1) c) := fun n => by
      induction n with
      | zero =>
        intro c hc
        rw [CITree.approxEq_iff_domTrunc_eq]
        refine ⟨(hbuild_root 0 c hc).trans (hbuild_root 1 c hc).symm, ?_⟩
        ext α
        simp only [CITree.mem_domTrunc, Nat.le_zero, List.length_eq_zero_iff]
        exact ⟨fun ⟨_, h⟩ => ⟨h ▸ (build 1 c).paths.root_mem, h⟩,
          fun ⟨_, h⟩ => ⟨h ▸ (build 0 c).paths.root_mem, h⟩⟩
      | succ n ih =>
        intro c hc
        rw [CITree.approxEq_iff_domTrunc_eq]
        refine ⟨(hbuild_root (n + 1) c hc).trans (hbuild_root (n + 2) c hc).symm, ?_⟩
        have hroot_n : ∀ p ∈ (rule c).premises, (build n p).root = p :=
          fun p hp => hbuild_root n p (hrule_prem c hc hp)
        have hroot_succ : ∀ p ∈ (rule c).premises, (build (n + 1) p).root = p :=
          fun p hp => hbuild_root (n + 1) p (hrule_prem c hc hp)
        ext α
        change α ∈ (CITree.ruleStack c (build n '' (rule c).premises)).domTrunc (n + 1) ↔
          α ∈ (CITree.ruleStack c (build (n + 1) '' (rule c).premises)).domTrunc (n + 1)
        rw [CITree.mem_domTrunc_ruleStack_succ_image hroot_n,
          CITree.mem_domTrunc_ruleStack_succ_image hroot_succ]
        refine or_congr_right (exists_congr fun a => and_congr_right fun ha => ?_)
        have heq_dom := (CITree.approxEq_iff_domTrunc_eq.mp (ih a (hrule_prem c hc ha))).2
        simp_rw [heq_dom]
    exact ⟨fun n => build n j,
      fun n => ⟨hbuild_approx n j hj, hbuild_root n j hj, hbuild_eq n j hj⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨t, ht⟩
    refine ⟨t, ht.isApproxSeq, ?_⟩
    let tlim := CITree.limSeq t
    have hlim_eq : ∀ n, (t n).ApproxEq n tlim :=
      CITree.approxEq_limSeq (fun n => ht.approxEq n)
    intro α hα
    let n := α.length + 1
    obtain ⟨_, hdom⟩ := CITree.approxEq_iff_domTrunc_eq.mp (hlim_eq n)
    have hα_n : α ∈ (t n).paths := by
      have hα_tr : α ∈ tlim.domTrunc n := ⟨hα, Nat.le_succ α.length⟩
      rw [← hdom] at hα_tr
      exact hα_tr.1
    have hchl : tlim.children α = (t n).children α := by
      ext a
      rw [CITree.mem_children, CITree.mem_children]
      have h1 : α ++ [a] ∈ tlim.paths ↔ α ++ [a] ∈ tlim.domTrunc n :=
        ⟨fun h => ⟨h, by simp [n]⟩, fun h => h.1⟩
      have h2 : α ++ [a] ∈ (t n).paths ↔ α ++ [a] ∈ (t n).domTrunc n :=
        ⟨fun h => ⟨h, by simp [n]⟩, fun h => h.1⟩
      rw [h1, h2, hdom]
    have hlab : tlim.nodeLabel α = (t n).nodeLabel α :=
      (nodeLabel_eq_limSeq ht.isApproxSeq n α).symm
    rw [hchl, hlab]
    exact isApproxProofTree_rule_lt (ht.isApproxProofTree n) hα_n (Nat.lt_succ_self α.length)
  tfae_have 3 → 1 := by
    rintro ⟨t, ht, hpt⟩
    refine (mem_gen_iff_exists_proofTree_forall_approxProofTree I γ j).mpr
      ⟨CITree.limSeq t, hpt, ht.limSeq_root, fun α hα n => ?_⟩
    obtain ⟨k, hk⟩ := (CITree.mem_paths_limSeq t α).mp hα
    have hkm : k ≤ n + k := Nat.le_add_left k n
    have happ := approxLe_of_le (fun m => ht.approxLe m) hkm
    have hα_nk : α ∈ (t (n + k)).paths := (happ.2 hk).1
    have hle_k : α.length ≤ k := hk.2
    have hsub := (ht.isApproxProofTree (n + k)).subtree α hα_nk (by omega)
    refine ⟨(t (n + k)).subtree α hα_nk, hsub.mono (by omega), ?_⟩
    simpa [CITree.root_subtree] using nodeLabel_eq_limSeq ht (n + k) α
  tfae_finish

/-- **Proposition 4.18** (`proof-trees.tex:426-432`): an inference system `I` is **bounded** if
there is a finite uniform upper bound `b : ℕ` on the cardinality of premises of every rule in
`I`. -/
def InferenceSystem.IsBounded (I : InferenceSystem U) : Prop :=
  ∃ b : ℕ, ∀ r ∈ I, r.premises.encard ≤ b

/-- Unfolding lemma for `InferenceSystem.IsBounded`. -/
theorem InferenceSystem.isBounded_def (I : InferenceSystem U) :
    I.IsBounded ↔ ∃ b : ℕ, ∀ r ∈ I, r.premises.encard ≤ b := Iff.rfl

/-- Any subsystem of a bounded inference system is bounded. -/
theorem InferenceSystem.IsBounded.mono {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂)
    (h₂ : I₂.IsBounded) : I₁.IsBounded :=
  let ⟨b, hb⟩ := h₂
  ⟨b, fun r hr => hb r (hI hr)⟩

/-- **Proposition 4.18** (`proof-trees.tex:429-432`): if `I` is bounded, the limit
`CITree.limSeq t` of any approximating proof sequence is a proof tree in `I`. -/
theorem IsApproxSeq.limSeq_isProofTree_of_isBounded {I : InferenceSystem U}
    (hb : I.IsBounded) {γ : Set U} {j : U} {t : ℕ → CITree U} (ht : IsApproxSeq I γ j t) :
    (CITree.limSeq t).IsProofTree I := by
  classical
  obtain ⟨b, hb_bound⟩ := hb
  let tlim := CITree.limSeq t
  intro α hα
  obtain ⟨n₀, hn₀⟩ := (CITree.mem_paths_limSeq t α).mp hα
  let n : ℕ := n₀ + 1
  have hlen_n : α.length < n := Nat.lt_succ_of_le hn₀.2
  let S : ℕ → Set U := fun d => (t (n + d)).children α
  have hα_mem (d : ℕ) : α ∈ (t (n + d)).paths :=
    ((approxLe_of_le (fun m => ht.approxLe m) (by omega : n₀ ≤ n + d)).2 hn₀).1
  have hS_mono : Monotone S := monotone_nat_of_le_succ fun d a ha => by
    have hmem_tr : α ++ [a] ∈ (t (n + d)).domTrunc (n + d) :=
      ⟨ha, by simp only [List.length_append, List.length_singleton]; omega⟩
    exact ((ht.approxLe (n + d)).2 hmem_tr).1
  have hS_encard (d : ℕ) : (S d).encard ≤ b :=
    hb_bound _ (isApproxProofTree_rule_lt (ht.isApproxProofTree (n + d)) (hα_mem d) (by omega))
  have hS_fin (d : ℕ) : (S d).Finite := Set.finite_of_encard_le_coe (hS_encard d)
  have hS_ncard (d : ℕ) : (S d).ncard ≤ b := by
    have hcast : ((S d).ncard : ℕ∞) = (S d).encard := (hS_fin d).cast_ncard_eq
    exact ENat.natCast_le_natCast.mp (hcast ▸ hS_encard d)
  have hbdd : BddAbove (Set.range fun d : ℕ => (S d).ncard) :=
    ⟨b, Set.forall_mem_range.mpr hS_ncard⟩
  obtain ⟨d₀, hd₀⟩ := Nat.sSup_mem (Set.range_nonempty _) hbdd
  have hS_stab : ∀ d ≥ d₀, S d = S d₀ := by
    intro d hd
    have hle : (S d).ncard ≤ (S d₀).ncard := by
      change (S d).ncard ≤ (fun d => (S d).ncard) d₀
      rw [hd₀]
      exact le_csSup hbdd ⟨d, rfl⟩
    exact (Set.eq_of_subset_of_ncard_le (hS_mono hd) hle (hS_fin d)).symm
  have hchl_eq : tlim.children α = S d₀ := by
    ext a
    simp only [tlim, CITree.mem_children, CITree.mem_paths_limSeq, CITree.mem_domTrunc]
    constructor
    · rintro ⟨m, hm_mem, hm_len⟩
      let m' := max m (n + d₀)
      have ha_m' : α ++ [a] ∈ (t m').paths :=
        ((approxLe_of_le (fun r => ht.approxLe r) (le_max_left m (n + d₀))).2
          ⟨hm_mem, hm_len⟩).1
      have hm'_eq : n + (m' - n) = m' := by omega
      have ha_S : a ∈ S (m' - n) := by simpa [S, hm'_eq] using ha_m'
      rwa [hS_stab (m' - n) (by omega)] at ha_S
    · intro ha
      refine ⟨n + d₀, ha, by simp only [List.length_append, List.length_singleton]; omega⟩
  have hrule_d₀ : ⟨S d₀, (t (n + d₀)).nodeLabel α⟩ ∈ I :=
    isApproxProofTree_rule_lt (ht.isApproxProofTree (n + d₀)) (hα_mem d₀) (by omega)
  rw [hchl_eq, ← nodeLabel_eq_limSeq ht (n + d₀) α]
  exact hrule_d₀

/-- **Corollary 4.19** (`proof-trees.tex:444-452`): boundedness equivalence: when `I` is bounded,
`j ∈ I.gen γ` iff `j` has a strongly approximating proof sequence iff `j` has an approximating
proof sequence. -/
theorem mem_gen_tfae_approxSeq_of_isBounded {I : InferenceSystem U} (hb : I.IsBounded)
    (γ : Set U) (j : U) :
    List.TFAE
      [j ∈ I.gen γ,
       ∃ t : ℕ → CITree U, IsStrongApproxSeq I γ j t,
       ∃ t : ℕ → CITree U, IsApproxSeq I γ j t] := by
  have htfae := mem_gen_tfae_approxSeq I γ j
  have h31 :
      (∃ t : ℕ → CITree U, IsApproxSeq I γ j t ∧ (CITree.limSeq t).IsProofTree I) →
        j ∈ I.gen γ := (htfae.out 3 1).mp
  tfae_have 1 → 2 := (htfae.out 1 2).mp
  tfae_have 2 → 3 := fun ⟨t, ht⟩ => ⟨t, ht.isApproxSeq⟩
  tfae_have 3 → 1 := fun ⟨t, ht⟩ => h31 ⟨t, ht, ht.limSeq_isProofTree_of_isBounded hb⟩
  tfae_finish

end ApproximatingSequences

end Papers.arxiv_1808_02943
