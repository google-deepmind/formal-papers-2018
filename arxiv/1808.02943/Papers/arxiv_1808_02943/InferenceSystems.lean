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

public import Papers.arxiv_1808_02943.FixedPointTheory
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Fintype.Pigeonhole

/-!
# Inference Systems, Coaxioms, and Corules

This module formalizes inference systems, their inductive, coinductive, and coaxiom-generated
fixed-point semantics, continuity of the one-step inference operator, reasoning principles, and
corules from Francesco Dagnino's paper *Coaxioms: flexible coinductive definitions by inference
systems* (`arXiv:1808.02943v4`, DOI `10.23638/LMCS-15(1:26)2019`), under standard Lean axioms.

## Main declarations

- **Inference rules and systems**: `InferenceRule`, `InferenceRule.axiom`, `InferenceSystem`,
  the one-step inference operator `InferenceSystem.op`, and algebraic properties (`op_mono`,
  `op_union`, `op_empty`, `op_image_axiom`).
- **Closed and consistent sets, `ind` and `coind`**: `InferenceSystem.IsClosed`,
  `InferenceSystem.IsConsistent`, bridges to `preFixedPoints` and `postFixedPoints`,
  `InferenceSystem.ind`, `InferenceSystem.coind`, Knaster–Tarski characterizations
  (`ind_eq_sInter_closed`, `coind_eq_sUnion_consistent`), `ind_principle`, `coind_principle`,
  `isFixedPt_ind`, `isFixedPt_coind`, and `ind_subset_coind`.
- **Continuity and iterative characterizations**: `isUpwardContinuous_op` (for rules with finite
  premise sets) with `ind_eq_iUnion_iterate`, and `isDownwardContinuous_op` (for conclusions with
  finitely many rules) with `coind_eq_iInter_iterate`.
- **Coaxioms and correspondence**: `InferenceSystem.extendWith`, `InferenceSystem.restrictTo`,
  `InferenceSystem.gen`, the correspondence results `op_extendWith`, `op_restrictTo`,
  `closureFixedPoint_op_eq_ind_extendWith`, `interiorFixedPoint_op_eq_coind_restrictTo`,
  `gen_eq_boundedFixedPoint`, `isFixedPt_gen`, `isGreatest_gen`, `gen_empty_eq_ind`,
  `gen_univ_eq_coind`, and `gen_mono_coaxioms`.
- **Reasoning principles**: `bounded_coinduction`, `gen_subset_iInf_iterate`,
  `gen_subset_iInter_iterate`, `gen_eq_iInf_iterate`, and `gen_eq_iInter_iterate`.
- **Corules**: `InferenceSystem.genCorules`, `genCorules_eq_boundedFixedPointFun`,
  `isFixedPt_genCorules`, `isGreatest_genCorules`, `genCorules_axioms_eq_gen`, `genCorules_eq_gen`,
  `genCorules_eq_gen_self`, `bounded_coinduction_corules`, `genCorules_subset_iInf_iterate`, and
  `genCorules_eq_iInf_iterate`.

## Source correspondence

- `coaxioms.tex` (`arXiv:1808.02943v4`, §2):
  - Rules and axioms (`coaxioms.tex:4-9`): `InferenceRule`, `InferenceRule.axiom`,
    `InferenceSystem`.
- `sem-coaxioms.tex` (`arXiv:1808.02943v4`, §2.2):
  - One-step inference operator (`sem-coaxioms.tex:6-12`): `InferenceSystem.op`, `mem_op`,
    `monotone_op`, `op_image_axiom`.
  - Closed/consistent sets and interpretations (`sem-coaxioms.tex:13-18`):
    `InferenceSystem.IsClosed`, `InferenceSystem.IsConsistent`, `InferenceSystem.ind`,
    `InferenceSystem.coind`, `ind_eq_sInter_closed`, `coind_eq_sUnion_consistent`.
  - Continuity and Kleene iteration (`sem-coaxioms.tex:20-25`): `isUpwardContinuous_op`,
    `ind_eq_iUnion_iterate`, `isDownwardContinuous_op`, `coind_eq_iInter_iterate`.
  - Coaxiom semantics (`sem-coaxioms.tex:27-37`): `InferenceSystem.extendWith`,
    `InferenceSystem.restrictTo`, `InferenceSystem.gen`.
- `fixed-point.tex` (`arXiv:1808.02943v4`, §3.3):
  - Theorem 3.14: `op_extendWith`, `op_restrictTo`,
    `closureFixedPoint_op_eq_ind_extendWith`, `interiorFixedPoint_op_eq_coind_restrictTo`,
    `gen_eq_boundedFixedPoint`, `isFixedPt_gen`, `isGreatest_gen`, `gen_empty_eq_ind`,
    `gen_univ_eq_coind`, `gen_mono_coaxioms`.
- `reasoning.tex` (`arXiv:1808.02943v4`, §5):
  - Completeness (`reasoning.tex:15-23`): `bounded_coinduction`.
  - Soundness (`reasoning.tex:58-64`): `gen_subset_iInf_iterate`, `gen_subset_iInter_iterate`,
    `gen_eq_iInf_iterate`, `gen_eq_iInter_iterate`.
- `corules.tex` (`arXiv:1808.02943v4`, §7):
  - Definition 7.1 and corule semantics (`corules.tex:13-58`): `InferenceSystem.genCorules`,
    `genCorules_eq_boundedFixedPointFun`, `isFixedPt_genCorules`, `isGreatest_genCorules`,
    `genCorules_axioms_eq_gen`, `genCorules_eq_gen`, `genCorules_eq_gen_self`,
    `bounded_coinduction_corules`, `genCorules_subset_iInf_iterate`,
    `genCorules_eq_iInf_iterate`.
-/

public section

namespace Papers.arxiv_1808_02943

section InferenceRulesAndSystems

/-- An inference rule over a universe of judgements `U`, consisting of a set of `premises` and a
`conclusion`. -/
@[ext]
structure InferenceRule (U : Type*) where
  /-- The set of premises required by the rule. -/
  premises : Set U
  /-- The conclusion (consequence) derived by the rule. -/
  conclusion : U

/-- An axiom rule with conclusion `c` and empty set of premises. -/
@[expose] def InferenceRule.axiom {U : Type*} (c : U) : InferenceRule U :=
  ⟨∅, c⟩

@[simp, grind =]
lemma InferenceRule.premises_axiom {U : Type*} (c : U) :
    (InferenceRule.axiom c).premises = ∅ := by rfl

@[simp, grind =]
lemma InferenceRule.conclusion_axiom {U : Type*} (c : U) :
    (InferenceRule.axiom c).conclusion = c := by rfl

@[simp, grind =]
lemma InferenceRule.axiom_inj {U : Type*} {c₁ c₂ : U} :
    InferenceRule.axiom c₁ = InferenceRule.axiom c₂ ↔ c₁ = c₂ :=
  ⟨fun h ↦ congrArg InferenceRule.conclusion h, fun h ↦ h ▸ rfl⟩

/-- `InferenceRule.axiom` is injective. -/
lemma InferenceRule.axiom_injective {U : Type*} :
    Function.Injective (InferenceRule.axiom : U → InferenceRule U) :=
  fun _ _ h ↦ InferenceRule.axiom_inj.mp h

/-- An inference system over a universe of judgements `U` is a set of inference rules. -/
abbrev InferenceSystem (U : Type*) := Set (InferenceRule U)

namespace InferenceSystem

variable {U : Type*}

/-- The one-step inference operator `F_I : Set U → Set U` associated with an inference system `I`:
`c ∈ op I S` iff there exists a rule `r ∈ I` with `r.premises ⊆ S` and `r.conclusion = c`. -/
@[expose] def op (I : InferenceSystem U) (S : Set U) : Set U :=
  {c : U | ∃ r ∈ I, r.premises ⊆ S ∧ r.conclusion = c}

/-- Definitional characterization of `InferenceSystem.op`. -/
theorem op_def (I : InferenceSystem U) (S : Set U) :
    op I S = {c : U | ∃ r ∈ I, r.premises ⊆ S ∧ r.conclusion = c} := by rfl

@[simp, grind =]
lemma mem_op {I : InferenceSystem U} {S : Set U} {c : U} :
    c ∈ op I S ↔ ∃ r ∈ I, r.premises ⊆ S ∧ r.conclusion = c := Iff.rfl

/-- If `r ∈ I` and `r.premises ⊆ S`, then `r.conclusion ∈ op I S`. -/
lemma conclusion_mem_op {I : InferenceSystem U} {S : Set U} {r : InferenceRule U}
    (hr : r ∈ I) (hprem : r.premises ⊆ S) : r.conclusion ∈ op I S :=
  ⟨r, hr, hprem, rfl⟩

/-- For any inference system `I`, the one-step operator `op I` is monotone. -/
theorem monotone_op (I : InferenceSystem U) : Monotone (op I) := by
  intro _ _ hS _ ⟨r, hrI, hprem, hconc⟩
  exact ⟨r, hrI, hprem.trans hS, hconc⟩

/-- `op` is monotone in both the inference system `I` and the judgement set `S`. -/
@[gcongr]
theorem op_mono {I₁ I₂ : InferenceSystem U} {S₁ S₂ : Set U}
    (hI : I₁ ⊆ I₂) (hS : S₁ ⊆ S₂) : op I₁ S₁ ⊆ op I₂ S₂ := by
  rintro _ ⟨r, hr, hprem, rfl⟩
  exact ⟨r, hI hr, hprem.trans hS, rfl⟩

/-- `op` is monotone in the inference system argument. -/
theorem op_mono_system {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂) (S : Set U) :
    op I₁ S ⊆ op I₂ S :=
  op_mono hI Set.Subset.rfl

/-- `op I` is monotone in the judgement set argument. -/
@[mono]
theorem op_mono_set (I : InferenceSystem U) {S₁ S₂ : Set U} (hS : S₁ ⊆ S₂) :
    op I S₁ ⊆ op I S₂ :=
  op_mono Set.Subset.rfl hS

/-- The one-step operator of a union of inference systems is the union of their operators. -/
theorem op_union (I₁ I₂ : InferenceSystem U) (S : Set U) :
    op (I₁ ∪ I₂) S = op I₁ S ∪ op I₂ S := by
  ext c
  simp only [mem_op, Set.mem_union]
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr₁ | hr₂, hprem, rfl⟩
    · exact Or.inl ⟨r, hr₁, hprem, rfl⟩
    · exact Or.inr ⟨r, hr₂, hprem, rfl⟩
  · rintro (⟨r, hr, hprem, rfl⟩ | ⟨r, hr, hprem, rfl⟩)
    · exact ⟨r, Or.inl hr, hprem, rfl⟩
    · exact ⟨r, Or.inr hr, hprem, rfl⟩

/-- Function-level form of `op_union`: `op (I₁ ∪ I₂) = op I₁ ⊔ op I₂`. -/
theorem op_union_eq_sup (I₁ I₂ : InferenceSystem U) :
    op (I₁ ∪ I₂) = op I₁ ⊔ op I₂ := by
  funext S
  exact op_union I₁ I₂ S

/-- The empty inference system derives no judgements. -/
@[simp]
theorem op_empty (S : Set U) : op (∅ : InferenceSystem U) S = ∅ := by
  ext c
  simp

/-- An inference system consisting solely of axioms for `γ` yields `γ` in one step. -/
@[simp]
theorem op_image_axiom (γ S : Set U) : op (InferenceRule.axiom '' γ) S = γ := by
  ext c
  simp only [mem_op, Set.mem_image]
  refine ⟨?_, fun hc ↦ ⟨InferenceRule.axiom c, ⟨c, hc, rfl⟩, Set.empty_subset S, rfl⟩⟩
  rintro ⟨r, ⟨x, hx, rfl⟩, _, rfl⟩
  exact hx

end InferenceSystem

end InferenceRulesAndSystems

section InductiveCoinductiveSemantics

namespace InferenceSystem

variable {U : Type*}

/-- A set of judgements `S` is *closed* under an inference system `I` if `op I S ⊆ S`. -/
@[expose] def IsClosed (I : InferenceSystem U) (S : Set U) : Prop :=
  op I S ⊆ S

/-- Definitional characterization of `InferenceSystem.IsClosed`. -/
theorem isClosed_def (I : InferenceSystem U) (S : Set U) :
    IsClosed I S ↔ op I S ⊆ S := Iff.rfl

@[simp, grind =]
lemma isClosed_iff (I : InferenceSystem U) (S : Set U) :
    IsClosed I S ↔ op I S ⊆ S := Iff.rfl

/-- Elementwise characterization of closed sets for `I`. -/
theorem isClosed_iff_forall (I : InferenceSystem U) (S : Set U) :
    IsClosed I S ↔ ∀ r ∈ I, r.premises ⊆ S → r.conclusion ∈ S := by
  simp only [isClosed_iff, Set.subset_def, mem_op, forall_exists_index, and_imp]
  exact ⟨fun h r hr hprem ↦ h r.conclusion r hr hprem rfl,
    fun h _ r hr hprem hconc ↦ hconc ▸ h r hr hprem⟩

/-- `S` is closed under `I` iff `S` is a pre-fixed point of `op I`. -/
theorem isClosed_iff_mem_preFixedPoints (I : InferenceSystem U) (S : Set U) :
    IsClosed I S ↔ S ∈ preFixedPoints (op I) := Iff.rfl

/-- The family of `I`-closed sets equals `preFixedPoints (op I)`. -/
theorem setOf_isClosed_eq_preFixedPoints (I : InferenceSystem U) :
    {S : Set U | IsClosed I S} = preFixedPoints (op I) := by rfl

/-- The family of `I`-closed sets forms a closure collection in `Set U`. -/
theorem isClosureCollection_isClosed (I : InferenceSystem U) :
    IsClosureCollection {S : Set U | IsClosed I S} :=
  isClosureCollection_preFixedPoints (monotone_op I)

/-- A set of judgements `S` is *consistent* with respect to an inference system `I` if
`S ⊆ op I S`. -/
@[expose] def IsConsistent (I : InferenceSystem U) (S : Set U) : Prop :=
  S ⊆ op I S

/-- Definitional characterization of `InferenceSystem.IsConsistent`. -/
theorem isConsistent_def (I : InferenceSystem U) (S : Set U) :
    IsConsistent I S ↔ S ⊆ op I S := Iff.rfl

@[simp, grind =]
lemma isConsistent_iff (I : InferenceSystem U) (S : Set U) :
    IsConsistent I S ↔ S ⊆ op I S := Iff.rfl

/-- Elementwise characterization of consistent sets for `I`. -/
theorem isConsistent_iff_forall (I : InferenceSystem U) (S : Set U) :
    IsConsistent I S ↔ ∀ c ∈ S, ∃ r ∈ I, r.premises ⊆ S ∧ r.conclusion = c := Iff.rfl

/-- `S` is consistent with respect to `I` iff `S` is a post-fixed point of `op I`. -/
theorem isConsistent_iff_mem_postFixedPoints (I : InferenceSystem U) (S : Set U) :
    IsConsistent I S ↔ S ∈ postFixedPoints (op I) := Iff.rfl

/-- The family of `I`-consistent sets equals `postFixedPoints (op I)`. -/
theorem setOf_isConsistent_eq_postFixedPoints (I : InferenceSystem U) :
    {S : Set U | IsConsistent I S} = postFixedPoints (op I) := by rfl

/-- The family of `I`-consistent sets forms a kernel collection in `Set U`. -/
theorem isKernelCollection_isConsistent (I : InferenceSystem U) :
    IsKernelCollection {S : Set U | IsConsistent I S} :=
  isKernelCollection_postFixedPoints (monotone_op I)

/-- The *inductive interpretation* of an inference system `I`, defined as the least fixed point
`lfp (op I)`. -/
noncomputable def ind (I : InferenceSystem U) : Set U :=
  lfp (op I)

/-- The *coinductive interpretation* of an inference system `I`, defined as the greatest fixed
point `gfp (op I)`. -/
noncomputable def coind (I : InferenceSystem U) : Set U :=
  gfp (op I)

/-- Definitional formula for `InferenceSystem.ind`. -/
theorem ind_def (I : InferenceSystem U) : ind I = lfp (op I) := by rfl

/-- Definitional formula for `InferenceSystem.coind`. -/
theorem coind_def (I : InferenceSystem U) : coind I = gfp (op I) := by rfl

/-- `ind I` is the intersection of all `I`-closed sets. -/
theorem ind_eq_sInter_closed (I : InferenceSystem U) :
    ind I = ⋂₀ {S : Set U | IsClosed I S} := by
  rw [ind_def, lfp_def, ← Set.sInf_eq_sInter]
  rfl

/-- `coind I` is the union of all `I`-consistent sets. -/
theorem coind_eq_sUnion_consistent (I : InferenceSystem U) :
    coind I = ⋃₀ {S : Set U | IsConsistent I S} := by
  rw [coind_def, gfp_def, ← Set.sSup_eq_sUnion]
  rfl

/-- Standard induction principle: if `S` is `I`-closed, then `ind I ⊆ S`. -/
theorem ind_principle {I : InferenceSystem U} {S : Set U} (hS : IsClosed I S) :
    ind I ⊆ S :=
  lfp_le hS

/-- Standard coinduction principle: if `S` is `I`-consistent, then `S ⊆ coind I`. -/
theorem coind_principle {I : InferenceSystem U} {S : Set U} (hS : IsConsistent I S) :
    S ⊆ coind I :=
  le_gfp hS

/-- `ind I` is a fixed point of `op I`. -/
theorem isFixedPt_ind (I : InferenceSystem U) : Function.IsFixedPt (op I) (ind I) :=
  apply_lfp (monotone_op I)

/-- `coind I` is a fixed point of `op I`. -/
theorem isFixedPt_coind (I : InferenceSystem U) : Function.IsFixedPt (op I) (coind I) :=
  apply_gfp (monotone_op I)

/-- `ind I` is closed under `I`. -/
theorem isClosed_ind (I : InferenceSystem U) : IsClosed I (ind I) :=
  (isFixedPt_ind I).le

/-- `coind I` is consistent with respect to `I`. -/
theorem isConsistent_coind (I : InferenceSystem U) : IsConsistent I (coind I) :=
  (isFixedPt_coind I).ge

/-- `ind I` is the least `I`-closed set. -/
theorem isLeast_closed_ind (I : InferenceSystem U) :
    IsLeast {S : Set U | IsClosed I S} (ind I) :=
  ⟨isClosed_ind I, fun _ hS ↦ ind_principle hS⟩

/-- `coind I` is the greatest `I`-consistent set. -/
theorem isGreatest_consistent_coind (I : InferenceSystem U) :
    IsGreatest {S : Set U | IsConsistent I S} (coind I) :=
  ⟨isConsistent_coind I, fun _ hS ↦ coind_principle hS⟩

/-- Every inductively derivable judgement is coinductively derivable: `ind I ⊆ coind I`. -/
theorem ind_subset_coind (I : InferenceSystem U) : ind I ⊆ coind I :=
  ind_principle (isFixedPt_coind I).le

/-- `ind` is monotone with respect to inclusion of inference systems. -/
@[mono]
theorem ind_mono {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂) : ind I₁ ⊆ ind I₂ :=
  lfp_mono fun S ↦ op_mono_system hI S

/-- `coind` is monotone with respect to inclusion of inference systems. -/
@[mono]
theorem coind_mono {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂) : coind I₁ ⊆ coind I₂ :=
  gfp_mono fun S ↦ op_mono_system hI S

end InferenceSystem

end InductiveCoinductiveSemantics

section ContinuityAndIteration

namespace InferenceSystem

variable {U : Type*}

private lemma finite_subset_iUnion_of_isChainSeq {S : ℕ → Set U} (hS : IsChainSeq S)
    {P : Set U} (hP : P.Finite) (hsub : P ⊆ ⋃ n : ℕ, S n) :
    ∃ n : ℕ, P ⊆ S n := by
  induction P, hP using Set.Finite.induction_on with
  | empty => exact ⟨0, Set.empty_subset _⟩
  | @insert a A _ _ ih =>
    obtain ⟨n, hn⟩ := ih ((Set.subset_insert a A).trans hsub)
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hsub (Set.mem_insert a A))
    rcases hS n m with hnm | hmn
    · exact ⟨m, Set.insert_subset hm (hn.trans hnm)⟩
    · exact ⟨n, Set.insert_subset (hmn hm) hn⟩

/-- If every rule in `I` has finitely many premises, then `op I` is upward continuous. -/
theorem isUpwardContinuous_op {I : InferenceSystem U} (hfin : ∀ r ∈ I, r.premises.Finite) :
    IsUpwardContinuous (op I) := by
  rw [isUpwardContinuous_iff]
  intro S hS
  rw [Set.iSup_eq_iUnion, Set.iSup_eq_iUnion]
  refine le_antisymm ?_ (Set.iUnion_subset fun n ↦ op_mono_set I (Set.subset_iUnion S n))
  intro c hc
  obtain ⟨r, hrI, hprem, rfl⟩ := hc
  obtain ⟨n, hn⟩ := finite_subset_iUnion_of_isChainSeq hS (hfin r hrI) hprem
  exact Set.mem_iUnion.mpr ⟨n, r, hrI, hn, rfl⟩

/-- If every rule in `I` has finitely many premises, then `ind I` equals the countable union
`⋃ n : ℕ, (op I)^[n] ∅`. -/
theorem ind_eq_iUnion_iterate {I : InferenceSystem U} (hfin : ∀ r ∈ I, r.premises.Finite) :
    ind I = ⋃ n : ℕ, (op I)^[n] ∅ := by
  rw [ind_def, lfp_eq_iSup_iterate (isUpwardContinuous_op hfin), Set.iSup_eq_iUnion,
    Set.bot_eq_empty]

private lemma omegaSup_eq_iSup {α : Type*} [CompleteLattice α]
    (c : OmegaCompletePartialOrder.Chain α) :
    OmegaCompletePartialOrder.ωSup c = ⨆ n : ℕ, c n :=
  le_antisymm (OmegaCompletePartialOrder.ωSup_le c _ (le_iSup c))
    (iSup_le (OmegaCompletePartialOrder.le_ωSup c))

private lemma op_iInter_of_antitone {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) {S : ℕ → Set U} (hS : Antitone S) :
    op I (⋂ n : ℕ, S n) = ⋂ n : ℕ, op I (S n) := by
  refine le_antisymm (Set.subset_iInter fun n ↦ op_mono_set I (Set.iInter_subset S n)) ?_
  intro c hc
  classical
  have hmem : ∀ n : ℕ, ∃ r ∈ I, r.premises ⊆ S n ∧ r.conclusion = c :=
    fun n ↦ Set.mem_iInter.mp hc n
  let f : ℕ → {r : InferenceRule U // r ∈ I ∧ r.conclusion = c} := fun n ↦
    ⟨Classical.choose (hmem n), (Classical.choose_spec (hmem n)).1,
      (Classical.choose_spec (hmem n)).2.2⟩
  have : Finite {r : InferenceRule U // r ∈ I ∧ r.conclusion = c} :=
    Set.Finite.to_subtype (hfin c)
  obtain ⟨r, hr_inf⟩ := Finite.exists_infinite_fiber f
  have hr_prem : ∀ n : ℕ, r.1.premises ⊆ S n := by
    intro n
    have hex : ∃ m ≥ n, f m = r := by
      by_contra hnone
      push Not at hnone
      have hsub : f ⁻¹' {r} ⊆ Set.Iio n := by
        intro m hm
        by_contra hge
        exact hnone m (not_lt.mp hge) hm
      exact ((Set.finite_lt_nat n).subset hsub).not_infinite (Set.infinite_coe_iff.mp hr_inf)
    obtain ⟨m, hmn, hfm⟩ := hex
    have hspec : (f m).1.premises ⊆ S m := (Classical.choose_spec (hmem m)).2.1
    rw [hfm] at hspec
    exact hspec.trans (hS hmn)
  exact ⟨r.1, r.2.1, Set.subset_iInter hr_prem, r.2.2⟩

/-- If every judgement is the conclusion of only finitely many rules in `I`, then `op I` is
downward continuous. -/
theorem isDownwardContinuous_op {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) :
    IsDownwardContinuous (op I) := by
  rw [isDownwardContinuous_iff_ωScottContinuous_dual]
  have hmono : Monotone (OrderDual.toDual ∘ op I ∘ OrderDual.ofDual) :=
    fun _ _ h ↦ OrderDual.toDual_le_toDual.mpr (monotone_op I (OrderDual.ofDual_le_ofDual.mpr h))
  refine OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup ⟨hmono, fun c ↦ ?_⟩
  rw [omegaSup_eq_iSup, omegaSup_eq_iSup]
  refine OrderDual.ofDual_inj.mp ?_
  let S : ℕ → Set U := fun n ↦ OrderDual.ofDual (c n)
  have hS : Antitone S := fun _ _ hij ↦ OrderDual.ofDual_le_ofDual.mpr (c.monotone hij)
  have hlhs : OrderDual.ofDual
      ((OrderDual.toDual ∘ op I ∘ OrderDual.ofDual) (⨆ n : ℕ, c n)) = op I (⋂ n : ℕ, S n) := by
    change op I (⨅ n : ℕ, S n) = op I (⋂ n : ℕ, S n)
    rw [Set.iInf_eq_iInter]
  have hrhs : OrderDual.ofDual (⨆ n : ℕ, (c.map ⟨_, hmono⟩) n) = ⋂ n : ℕ, op I (S n) := by
    change ⨅ n : ℕ, op I (S n) = ⋂ n : ℕ, op I (S n)
    rw [Set.iInf_eq_iInter]
  rw [hlhs, hrhs]
  exact op_iInter_of_antitone hfin hS

/-- If every judgement is the conclusion of only finitely many rules in `I`, then `coind I` equals
the countable intersection `⋂ n : ℕ, (op I)^[n] Set.univ`. -/
theorem coind_eq_iInter_iterate {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) :
    coind I = ⋂ n : ℕ, (op I)^[n] Set.univ := by
  rw [coind_def, gfp_eq_iInf_iterate (isDownwardContinuous_op hfin), Set.iInf_eq_iInter,
    Set.top_eq_univ]

end InferenceSystem

end ContinuityAndIteration

section CoaxiomsSemantics

namespace InferenceSystem

variable {U : Type*}

/-- Enrich an inference system `I` with a set of coaxioms `γ` viewed as axioms:
`extendWith I γ = I ∪ InferenceRule.axiom '' γ`. -/
@[expose] def extendWith (I : InferenceSystem U) (γ : Set U) : InferenceSystem U :=
  I ∪ InferenceRule.axiom '' γ

/-- Definitional formula for `InferenceSystem.extendWith`. -/
theorem extendWith_def (I : InferenceSystem U) (γ : Set U) :
    extendWith I γ = I ∪ InferenceRule.axiom '' γ := by rfl

@[simp, grind =]
lemma mem_extendWith {I : InferenceSystem U} {γ : Set U} {r : InferenceRule U} :
    r ∈ extendWith I γ ↔ r ∈ I ∨ r ∈ InferenceRule.axiom '' γ := Iff.rfl

/-- Every rule of `I` belongs to `extendWith I γ`. -/
lemma subset_extendWith (I : InferenceSystem U) (γ : Set U) : I ⊆ extendWith I γ :=
  Set.subset_union_left

/-- Every coaxiom `c ∈ γ` gives an axiom rule in `extendWith I γ`. -/
lemma axiom_mem_extendWith {I : InferenceSystem U} {γ : Set U} {c : U} (hc : c ∈ γ) :
    InferenceRule.axiom c ∈ extendWith I γ :=
  Or.inr ⟨c, hc, rfl⟩

/-- Extending `I` with the empty set of coaxioms leaves `I` unchanged. -/
@[simp]
theorem extendWith_empty (I : InferenceSystem U) : extendWith I ∅ = I := by
  simp [extendWith_def]

/-- `extendWith` is monotone in both the inference system and the coaxiom set. -/
@[gcongr]
theorem extendWith_mono {I₁ I₂ : InferenceSystem U} {γ₁ γ₂ : Set U}
    (hI : I₁ ⊆ I₂) (hγ : γ₁ ⊆ γ₂) : extendWith I₁ γ₁ ⊆ extendWith I₂ γ₂ :=
  Set.union_subset_union hI (Set.image_mono hγ)

/-- Restrict an inference system `I` to rules whose conclusion belongs to `S`:
`restrictTo I S = {r ∈ I | r.conclusion ∈ S}`. -/
@[expose] def restrictTo (I : InferenceSystem U) (S : Set U) : InferenceSystem U :=
  {r ∈ I | r.conclusion ∈ S}

/-- Definitional formula for `InferenceSystem.restrictTo`. -/
theorem restrictTo_def (I : InferenceSystem U) (S : Set U) :
    restrictTo I S = {r ∈ I | r.conclusion ∈ S} := by rfl

@[simp, grind =]
lemma mem_restrictTo {I : InferenceSystem U} {S : Set U} {r : InferenceRule U} :
    r ∈ restrictTo I S ↔ r ∈ I ∧ r.conclusion ∈ S := Iff.rfl

/-- `restrictTo I S` is a subset of `I`. -/
lemma restrictTo_subset (I : InferenceSystem U) (S : Set U) : restrictTo I S ⊆ I :=
  fun _ hr ↦ hr.1

/-- Restricting `I` to `Set.univ` leaves `I` unchanged. -/
@[simp]
theorem restrictTo_univ (I : InferenceSystem U) : restrictTo I Set.univ = I := by
  ext r
  simp

/-- Restricting `I` to `∅` gives the empty inference system. -/
@[simp]
theorem restrictTo_empty (I : InferenceSystem U) : restrictTo I ∅ = ∅ := by
  ext r
  simp

/-- `restrictTo` is monotone in both the inference system and the target judgement set. -/
@[gcongr]
theorem restrictTo_mono {I₁ I₂ : InferenceSystem U} {S₁ S₂ : Set U}
    (hI : I₁ ⊆ I₂) (hS : S₁ ⊆ S₂) : restrictTo I₁ S₁ ⊆ restrictTo I₂ S₂ :=
  fun _ ⟨hrI, hrS⟩ ↦ ⟨hI hrI, hS hrS⟩

/-- The interpretation of an inference system `I` generated by a set of coaxioms `γ`:
`gen I γ = coind (restrictTo I (ind (extendWith I γ)))`. -/
noncomputable def gen (I : InferenceSystem U) (γ : Set U) : Set U :=
  coind (restrictTo I (ind (extendWith I γ)))

/-- Definitional formula for `InferenceSystem.gen`. -/
theorem gen_def (I : InferenceSystem U) (γ : Set U) :
    gen I γ = coind (restrictTo I (ind (extendWith I γ))) := by rfl

/-- **Theorem 3.14 (1)** (`fixed-point.tex:357-365`): the one-step operator of
`extendWith I γ` agrees with `extendOp (op I) γ`. -/
theorem op_extendWith (I : InferenceSystem U) (γ : Set U) :
    op (extendWith I γ) = extendOp (op I) γ := by
  ext S c
  rw [extendWith_def, op_union, op_image_axiom, extendOp_apply]

/-- Evaluation formula for `op (extendWith I γ) S`. -/
theorem op_extendWith_apply (I : InferenceSystem U) (γ S : Set U) :
    op (extendWith I γ) S = op I S ∪ γ := by
  rw [op_extendWith, extendOp_apply]

/-- **Theorem 3.14 (2)** (`fixed-point.tex:357-365`): the one-step operator of
`restrictTo I β` agrees with `restrictOp (op I) β`. -/
theorem op_restrictTo (I : InferenceSystem U) (β : Set U) :
    op (restrictTo I β) = restrictOp (op I) β := by
  ext S c
  simp only [mem_op, mem_restrictTo, restrictOp_apply, Set.mem_inter_iff]
  exact ⟨fun ⟨r, ⟨hrI, hrβ⟩, hprem, hconc⟩ ↦ ⟨⟨r, hrI, hprem, hconc⟩, hconc ▸ hrβ⟩,
    fun ⟨⟨r, hrI, hprem, hconc⟩, hcβ⟩ ↦ ⟨r, ⟨hrI, hconc ▸ hcβ⟩, hprem, hconc⟩⟩

/-- Evaluation formula for `op (restrictTo I β) S`. -/
theorem op_restrictTo_apply (I : InferenceSystem U) (β S : Set U) :
    op (restrictTo I β) S = op I S ∩ β := by
  rw [op_restrictTo, restrictOp_apply]

/-- **Theorem 3.14 (3)** (`fixed-point.tex:357-365`): `Order.closureFixedPoint (op I) γ` equals
`ind (extendWith I γ)`. -/
theorem closureFixedPoint_op_eq_ind_extendWith (I : InferenceSystem U) (γ : Set U) :
    Order.closureFixedPoint (op I) γ = ind (extendWith I γ) := by
  rw [closureFixedPoint_eq_lfp_extendOp, ← op_extendWith, ind_def]

/-- **Theorem 3.14 (4)** (`fixed-point.tex:357-365`): `Order.interiorFixedPoint (op I) β` equals
`coind (restrictTo I β)`. -/
theorem interiorFixedPoint_op_eq_coind_restrictTo (I : InferenceSystem U) (β : Set U) :
    Order.interiorFixedPoint (op I) β = coind (restrictTo I β) := by
  rw [interiorFixedPoint_eq_gfp_restrictOp, ← op_restrictTo, coind_def]

/-- **Theorem 3.14** (`fixed-point.tex:357-365, 392-399`): the interpretation `gen I γ` equals
the bounded fixed point `boundedFixedPoint (op I) γ`. -/
theorem gen_eq_boundedFixedPoint (I : InferenceSystem U) (γ : Set U) :
    gen I γ = boundedFixedPoint (op I) γ := by
  rw [gen_def, ← interiorFixedPoint_op_eq_coind_restrictTo,
    ← closureFixedPoint_op_eq_ind_extendWith, boundedFixedPoint_def]

/-- `gen I γ` is contained in `ind (extendWith I γ)`. -/
theorem gen_subset_ind_extendWith (I : InferenceSystem U) (γ : Set U) :
    gen I γ ⊆ ind (extendWith I γ) := by
  rw [gen_eq_boundedFixedPoint, ← closureFixedPoint_op_eq_ind_extendWith]
  exact boundedFixedPoint_le_closureFixedPoint (op I) γ

/-- `gen I γ` is a fixed point of the one-step inference operator `op I`. -/
theorem isFixedPt_gen (I : InferenceSystem U) (γ : Set U) :
    Function.IsFixedPt (op I) (gen I γ) := by
  rw [gen_eq_boundedFixedPoint]
  exact isFixedPt_boundedFixedPoint (monotone_op I) γ

/-- `gen I γ` is closed under `I`. -/
theorem isClosed_gen (I : InferenceSystem U) (γ : Set U) : IsClosed I (gen I γ) :=
  (isFixedPt_gen I γ).le

/-- `gen I γ` is consistent with respect to `I`. -/
theorem isConsistent_gen (I : InferenceSystem U) (γ : Set U) : IsConsistent I (gen I γ) :=
  (isFixedPt_gen I γ).ge

/-- `gen I γ` is the greatest fixed point of `op I` contained in `ind (extendWith I γ)`. -/
theorem isGreatest_gen (I : InferenceSystem U) (γ : Set U) :
    IsGreatest {S ∈ Function.fixedPoints (op I) | S ⊆ ind (extendWith I γ)} (gen I γ) := by
  rw [gen_eq_boundedFixedPoint, ← closureFixedPoint_op_eq_ind_extendWith]
  exact isGreatest_boundedFixedPoint (monotone_op I) γ

/-- With no coaxioms (`γ = ∅`), `gen I ∅` coincides with the inductive interpretation `ind I`. -/
theorem gen_empty_eq_ind (I : InferenceSystem U) : gen I ∅ = ind I := by
  rw [gen_eq_boundedFixedPoint, ← Set.bot_eq_empty,
    boundedFixedPoint_bot_eq_lfp (monotone_op I), ind_def]

/-- With all judgements as coaxioms (`γ = Set.univ`), `gen I Set.univ` coincides with the
coinductive interpretation `coind I`. -/
theorem gen_univ_eq_coind (I : InferenceSystem U) : gen I Set.univ = coind I := by
  rw [gen_eq_boundedFixedPoint, ← Set.top_eq_univ, boundedFixedPoint_top_eq_gfp, coind_def]

/-- `gen I` is monotone in the set of coaxioms. -/
@[mono]
theorem gen_mono_coaxioms (I : InferenceSystem U) : Monotone (gen I) := by
  intro γ₁ γ₂ hγ
  rw [gen_eq_boundedFixedPoint, gen_eq_boundedFixedPoint]
  exact boundedFixedPoint_mono_gen (op I) hγ

/-- `gen` is monotone in the inference system argument. -/
theorem gen_mono_system {I₁ I₂ : InferenceSystem U} (hI : I₁ ⊆ I₂) (γ : Set U) :
    gen I₁ γ ⊆ gen I₂ γ := by
  rw [gen_def, gen_def]
  exact coind_mono (restrictTo_mono hI (ind_mono (extendWith_mono hI Set.Subset.rfl)))

/-- For any coaxiom set `γ`, `ind I ⊆ gen I γ`. -/
theorem ind_subset_gen (I : InferenceSystem U) (γ : Set U) : ind I ⊆ gen I γ := by
  rw [← gen_empty_eq_ind I]
  exact gen_mono_coaxioms I (Set.empty_subset γ)

/-- For any coaxiom set `γ`, `gen I γ ⊆ coind I`. -/
theorem gen_subset_coind (I : InferenceSystem U) (γ : Set U) : gen I γ ⊆ coind I := by
  rw [← gen_univ_eq_coind I]
  exact gen_mono_coaxioms I (Set.subset_univ γ)

/-- Every fixed point of `op I` is generated by itself as a coaxiom set. -/
theorem gen_eq_self_of_isFixedPt {I : InferenceSystem U} {S : Set U}
    (hS : Function.IsFixedPt (op I) S) : gen I S = S := by
  rw [gen_eq_boundedFixedPoint]
  exact boundedFixedPoint_eq_self_of_isFixedPt hS

/-- The range of `gen I` as `γ` varies over `Set U` is precisely `Function.fixedPoints (op I)`. -/
theorem range_gen (I : InferenceSystem U) :
    Set.range (gen I) = Function.fixedPoints (op I) := by
  ext S
  refine ⟨?_, fun hS ↦ ⟨S, gen_eq_self_of_isFixedPt hS⟩⟩
  rintro ⟨γ, rfl⟩
  exact isFixedPt_gen I γ

end InferenceSystem

end CoaxiomsSemantics

section ReasoningPrinciples

namespace InferenceSystem

variable {U : Type*}

/-- Bounded coinduction principle for inference systems with coaxioms: if `S` is `I`-consistent
and `S ⊆ ind (extendWith I γ)`, then `S ⊆ gen I γ`. -/
theorem bounded_coinduction {I : InferenceSystem U} {γ S : Set U}
    (hcons : IsConsistent I S) (hsub : S ⊆ ind (extendWith I γ)) :
    S ⊆ gen I γ := by
  rw [gen_eq_boundedFixedPoint]
  rw [← closureFixedPoint_op_eq_ind_extendWith] at hsub
  exact boundedCoinduction hcons hsub

/-- Soundness bound for `gen I γ` via lattice infimum of iterates starting from
`ind (extendWith I γ)`. -/
theorem gen_subset_iInf_iterate (I : InferenceSystem U) (γ : Set U) :
    gen I γ ⊆ ⨅ n : ℕ, (op I)^[n] (ind (extendWith I γ)) := by
  rw [gen_eq_boundedFixedPoint, ← closureFixedPoint_op_eq_ind_extendWith]
  refine le_iInf fun n ↦ ?_
  induction n with
  | zero => exact boundedFixedPoint_le_closureFixedPoint (op I) γ
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      boundedFixedPoint (op I) γ
          = op I (boundedFixedPoint (op I) γ) :=
            (isFixedPt_boundedFixedPoint (monotone_op I) γ).symm
      _ ⊆ op I ((op I)^[n] (Order.closureFixedPoint (op I) γ)) := monotone_op I ih

/-- Soundness bound for `gen I γ` via countable intersection of iterates starting from
`ind (extendWith I γ)`. -/
theorem gen_subset_iInter_iterate (I : InferenceSystem U) (γ : Set U) :
    gen I γ ⊆ ⋂ n : ℕ, (op I)^[n] (ind (extendWith I γ)) := by
  rw [← Set.iInf_eq_iInter]
  exact gen_subset_iInf_iterate I γ

/-- If `op I` is downward continuous, then `gen I γ` equals
`⨅ n : ℕ, (op I)^[n] (ind (extendWith I γ))`. -/
theorem gen_eq_iInf_iterate {I : InferenceSystem U} (hcont : IsDownwardContinuous (op I))
    (γ : Set U) :
    gen I γ = ⨅ n : ℕ, (op I)^[n] (ind (extendWith I γ)) := by
  rw [gen_eq_boundedFixedPoint, ← closureFixedPoint_op_eq_ind_extendWith]
  exact boundedFixedPoint_eq_iInf_iterate (monotone_op I) hcont γ

/-- If `op I` is downward continuous, then `gen I γ` equals
`⋂ n : ℕ, (op I)^[n] (ind (extendWith I γ))`. -/
theorem gen_eq_iInter_iterate {I : InferenceSystem U} (hcont : IsDownwardContinuous (op I))
    (γ : Set U) :
    gen I γ = ⋂ n : ℕ, (op I)^[n] (ind (extendWith I γ)) := by
  rw [← Set.iInf_eq_iInter]
  exact gen_eq_iInf_iterate hcont γ

/-- If every judgement is the conclusion of only finitely many rules in `I`, then `gen I γ`
equals `⨅ n : ℕ, (op I)^[n] (ind (extendWith I γ))`. -/
theorem gen_eq_iInf_iterate_of_finite {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) (γ : Set U) :
    gen I γ = ⨅ n : ℕ, (op I)^[n] (ind (extendWith I γ)) :=
  gen_eq_iInf_iterate (isDownwardContinuous_op hfin) γ

/-- If every judgement is the conclusion of only finitely many rules in `I`, then `gen I γ`
equals `⋂ n : ℕ, (op I)^[n] (ind (extendWith I γ))`. -/
theorem gen_eq_iInter_iterate_of_finite {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) (γ : Set U) :
    gen I γ = ⋂ n : ℕ, (op I)^[n] (ind (extendWith I γ)) :=
  gen_eq_iInter_iterate (isDownwardContinuous_op hfin) γ

end InferenceSystem

end ReasoningPrinciples

section Corules

namespace InferenceSystem

variable {U : Type*}

/-- **Definition 7.1** (`corules.tex:13-16, 18-26`): the interpretation of an inference system
with corules `(I, J)`, defined by `genCorules I J = coind (restrictTo I (ind (I ∪ J)))`. -/
noncomputable def genCorules (I J : InferenceSystem U) : Set U :=
  coind (restrictTo I (ind (I ∪ J)))

/-- Definitional formula for `InferenceSystem.genCorules`. -/
theorem genCorules_def (I J : InferenceSystem U) :
    genCorules I J = coind (restrictTo I (ind (I ∪ J))) := by rfl

/-- `genCorules I J` agrees with `boundedFixedPointFun (op I) (op J)`. -/
theorem genCorules_eq_boundedFixedPointFun (I J : InferenceSystem U) :
    genCorules I J = boundedFixedPointFun (op I) (op J) := by
  rw [genCorules_def, ← interiorFixedPoint_op_eq_coind_restrictTo, boundedFixedPointFun_def,
    ind_def, op_union_eq_sup]

/-- `genCorules I J` is contained in `ind (I ∪ J)`. -/
theorem genCorules_subset_ind_union (I J : InferenceSystem U) :
    genCorules I J ⊆ ind (I ∪ J) := by
  rw [genCorules_def, ← interiorFixedPoint_op_eq_coind_restrictTo]
  exact Order.interiorFixedPoint_le (op I) (ind (I ∪ J))

/-- `genCorules I J` is a fixed point of `op I`. -/
theorem isFixedPt_genCorules (I J : InferenceSystem U) :
    Function.IsFixedPt (op I) (genCorules I J) := by
  rw [genCorules_eq_boundedFixedPointFun]
  exact isFixedPt_boundedFixedPointFun (monotone_op I) (monotone_op J)

/-- `genCorules I J` is closed under `I`. -/
theorem isClosed_genCorules (I J : InferenceSystem U) : IsClosed I (genCorules I J) :=
  (isFixedPt_genCorules I J).le

/-- `genCorules I J` is consistent with respect to `I`. -/
theorem isConsistent_genCorules (I J : InferenceSystem U) : IsConsistent I (genCorules I J) :=
  (isFixedPt_genCorules I J).ge

/-- `genCorules I J` is the greatest fixed point of `op I` contained in `ind (I ∪ J)`. -/
theorem isGreatest_genCorules (I J : InferenceSystem U) :
    IsGreatest {S ∈ Function.fixedPoints (op I) | S ⊆ ind (I ∪ J)} (genCorules I J) := by
  rw [genCorules_eq_boundedFixedPointFun, ind_def, op_union_eq_sup]
  exact isGreatest_boundedFixedPointFun (monotone_op I) (monotone_op J)

/-- When the corules are axioms `InferenceRule.axiom '' γ`, `genCorules` reduces to `gen`. -/
theorem genCorules_axioms_eq_gen (I : InferenceSystem U) (γ : Set U) :
    genCorules I (InferenceRule.axiom '' γ) = gen I γ := by
  rw [genCorules_def, gen_def, extendWith_def]

/-- Every corule-generated interpretation is also generated by the coaxiom set `ind (I ∪ J)`. -/
theorem genCorules_eq_gen (I J : InferenceSystem U) :
    genCorules I J = gen I (ind (I ∪ J)) := by
  rw [genCorules_eq_boundedFixedPointFun, gen_eq_boundedFixedPoint, ind_def, op_union_eq_sup]
  exact boundedFixedPointFun_eq_boundedFixedPoint (monotone_op I) (monotone_op J)

/-- Every corule-generated interpretation is generated by itself as a coaxiom set. -/
theorem genCorules_eq_gen_self (I J : InferenceSystem U) :
    genCorules I J = gen I (genCorules I J) := by
  rw [genCorules_eq_boundedFixedPointFun, gen_eq_boundedFixedPoint]
  exact boundedFixedPointFun_eq_boundedFixedPoint_self (monotone_op I) (monotone_op J)

/-- Bounded coinduction principle for inference systems with corules: if `S` is `I`-consistent and
`S ⊆ ind (I ∪ J)`, then `S ⊆ genCorules I J`. -/
theorem bounded_coinduction_corules {I J : InferenceSystem U} {S : Set U}
    (hcons : IsConsistent I S) (hsub : S ⊆ ind (I ∪ J)) :
    S ⊆ genCorules I J := by
  rw [genCorules_eq_boundedFixedPointFun]
  rw [ind_def, op_union_eq_sup] at hsub
  exact boundedCoinductionFun hcons hsub

/-- Soundness bound for `genCorules I J` via lattice infimum of iterates starting from
`ind (I ∪ J)`. -/
theorem genCorules_subset_iInf_iterate (I J : InferenceSystem U) :
    genCorules I J ⊆ ⨅ n : ℕ, (op I)^[n] (ind (I ∪ J)) := by
  refine le_iInf fun n ↦ ?_
  induction n with
  | zero => exact genCorules_subset_ind_union I J
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    calc
      genCorules I J = op I (genCorules I J) := (isFixedPt_genCorules I J).symm
      _ ⊆ op I ((op I)^[n] (ind (I ∪ J))) := monotone_op I ih

/-- Soundness bound for `genCorules I J` via countable intersection of iterates starting from
`ind (I ∪ J)`. -/
theorem genCorules_subset_iInter_iterate (I J : InferenceSystem U) :
    genCorules I J ⊆ ⋂ n : ℕ, (op I)^[n] (ind (I ∪ J)) := by
  rw [← Set.iInf_eq_iInter]
  exact genCorules_subset_iInf_iterate I J

/-- If `op I` is downward continuous, then `genCorules I J` equals
`⨅ n : ℕ, (op I)^[n] (ind (I ∪ J))`. -/
theorem genCorules_eq_iInf_iterate {I : InferenceSystem U}
    (hcont : IsDownwardContinuous (op I)) (J : InferenceSystem U) :
    genCorules I J = ⨅ n : ℕ, (op I)^[n] (ind (I ∪ J)) := by
  have hpre : op I (ind (I ∪ J)) ⊆ ind (I ∪ J) := by
    calc
      op I (ind (I ∪ J)) ⊆ op (I ∪ J) (ind (I ∪ J)) := op_mono_system Set.subset_union_left _
      _ = ind (I ∪ J) := isFixedPt_ind (I ∪ J)
  rw [genCorules_def, ← interiorFixedPoint_op_eq_coind_restrictTo]
  exact interiorFixedPoint_eq_iInf_iterate (monotone_op I) hpre hcont

/-- If `op I` is downward continuous, then `genCorules I J` equals
`⋂ n : ℕ, (op I)^[n] (ind (I ∪ J))`. -/
theorem genCorules_eq_iInter_iterate {I : InferenceSystem U}
    (hcont : IsDownwardContinuous (op I)) (J : InferenceSystem U) :
    genCorules I J = ⋂ n : ℕ, (op I)^[n] (ind (I ∪ J)) := by
  rw [← Set.iInf_eq_iInter]
  exact genCorules_eq_iInf_iterate hcont J

/-- If every judgement is the conclusion of only finitely many rules in `I`, then `genCorules I J`
equals `⨅ n : ℕ, (op I)^[n] (ind (I ∪ J))`. -/
theorem genCorules_eq_iInf_iterate_of_finite {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) (J : InferenceSystem U) :
    genCorules I J = ⨅ n : ℕ, (op I)^[n] (ind (I ∪ J)) :=
  genCorules_eq_iInf_iterate (isDownwardContinuous_op hfin) J

/-- If every judgement is the conclusion of only finitely many rules in `I`, then `genCorules I J`
equals `⋂ n : ℕ, (op I)^[n] (ind (I ∪ J))`. -/
theorem genCorules_eq_iInter_iterate_of_finite {I : InferenceSystem U}
    (hfin : ∀ c : U, {r ∈ I | r.conclusion = c}.Finite) (J : InferenceSystem U) :
    genCorules I J = ⋂ n : ℕ, (op I)^[n] (ind (I ∪ J)) :=
  genCorules_eq_iInter_iterate (isDownwardContinuous_op hfin) J

end InferenceSystem

end Corules

end Papers.arxiv_1808_02943
