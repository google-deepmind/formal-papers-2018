module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Martin-Maroto, Gonzalo G. de
   Polavieja, "Algebraic Machine Learning", arXiv:1803.05252 (v1),
   https://arxiv.org/abs/1803.05252. Original paper copyright (c) 2018 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1803_05252.Defs
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Algebraic Machine Learning: Dual Inversion, Pinning, and Trace Consistency

Formalization of dual term inversion, the dual-inversion memorizing model and nonexistence of a
global least-free model, pinning-relation generation and algebraic freedom, positive-entailment
counterexample and repair, and trace-constraint consistency for `arXiv:1803.05252v1` (*Algebraic
Machine Learning* by Fernando Martin-Maroto and Gonzalo G. de Polavieja; pinned to
`main.tex`).

## Main declarations

- `invertedAtomizedModel`, `termInversion`, `dualMemorizingModel`, `leastFreeModel_nonexistence`:
  Theorem 2 and Section 3.4 dual-inversion memorizing model with the 3-constant refutation
  showing no global least-free model exists in general.
- `finPinningRelSet`, `pinningFree_pos`, `pinningFree_neg`, `pinningFree_atomLarger`,
  `pinningFree_isFreer`: Algorithm 6 and Theorem 3.
- `positiveEntail_literal_counterexample`, `positiveEntail_repair`,
  `entailsPos_posOnly_of_consistent`: Theorem 4 (counterexample and repaired statement) and
  positive-only Horn corollary (Section 2.9).
- `addDualAtomToDualConst`, `findStronglyDiscriminantConstant`, `addMasterAtomToConst`,
  `addDualEdgeToDualTerm`, `addMasterAtomToDualUncovered`, `traceConsistence_of_dual_model`,
  `traceConsistence_of_consistent`: Algorithms 1 & 2 step invariants and Theorem 7.

## Source correspondence

- `main.tex` Sections 2.5--2.6, 2.9, 3.4, Appendix B (Theorems 2, 3, 4, 7), and Appendix C
  (Algorithms 1, 2, 6).

## Formalization notes

- Section 3.4 (`main.tex:5956, 5962`) remarks that a unique global least-free model exists;
  refuted on `Fin 3` in `leastFreeModel_nonexistence` (exact order given by
  `dualMemorizingModel_modelLe_iff`).
- Theorem 4 (Appendix B, `main.tex:6845-6849`) omits consistency of `¬p ∧ R`; captured in
  `positiveEntail_literal_counterexample` and formalized with consistency in
  `positiveEntail_repair`.
- Algorithm 1 (`negTrace_step_resolves`) makes explicit the shared-constant exclusion guard
  `¬ S.mReach (.const c) (.term b)`, and Theorem 7 (`traceConsistence_of_consistent`) proves
  existential realizability via `extendWithMasterAndSharedDual` (see `README.md`).
-/

public section

namespace Papers.arxiv_1803_05252

universe u v w

/-! ### Section 1: Term inversion and dual-inversion memorizing model (Theorem 2, §3.4) -/

/-- The atomized model over constants `C` and dual atoms `B` obtained by inverting a dual atom
assignment `dualAtoms : C → Set B`: constant `c` contains atom `ξ` iff `ξ ∉ dualAtoms c`. -/
def invertedAtomizedModel {C : Type u} {B : Type w} (dualAtoms : C → Set B) :
    AtomizedModel C B where
  constAtoms c := {ξ : B | ξ ∉ dualAtoms c}

lemma invertedAtomizedModel_def {C : Type u} {B : Type w} (dualAtoms : C → Set B) :
    invertedAtomizedModel dualAtoms = ⟨fun c ↦ {ξ : B | ξ ∉ dualAtoms c}⟩ := by
  unfold invertedAtomizedModel; rfl

@[simp, grind =]
lemma invertedAtomizedModel_constAtoms {C : Type u} {B : Type w}
    (dualAtoms : C → Set B) (c : C) :
    (invertedAtomizedModel dualAtoms).constAtoms c = {ξ : B | ξ ∉ dualAtoms c} := by
  rw [invertedAtomizedModel_def]

private lemma not_mem_inverted_termAtoms_iff {C : Type u} {B : Type w}
    (dualAtoms : C → Set B) (k : FreeSemilatSup C) (ξ : B) :
    ξ ∉ (invertedAtomizedModel dualAtoms).termAtoms k ↔
      ξ ∈ ⋂ c ∈ k.toSet, dualAtoms c := by
  simp only [AtomizedModel.mem_termAtoms, invertedAtomizedModel_constAtoms, Set.mem_ofPred_eq,
    Set.mem_iInter, FreeSemilatSup.mem_toSet, not_exists, not_and, not_not]

/-- **Theorem 2** (Appendix B, `main.tex:6802-6821`, `label: termInversion`): In the inverted
atomized model built from `dualAtoms`, a dual atom set `dualK` satisfies
`ξ ∈ dualK ↔ φ_ξ ∉ termAtoms k` for all `ξ` if and only if `dualK` equals the intersection
`⋂ c ∈ k.toSet, dualAtoms c`. -/
theorem termInversion {C : Type u} {B : Type w} (dualAtoms : C → Set B)
    (k : FreeSemilatSup C) (dualK : Set B) :
    (∀ ξ : B, ξ ∈ dualK ↔ ξ ∉ (invertedAtomizedModel dualAtoms).termAtoms k) ↔
      dualK = ⋂ c ∈ k.toSet, dualAtoms c := by
  simp only [not_mem_inverted_termAtoms_iff, Set.ext_iff]

/-- Dual order reversal under `invertedAtomizedModel` (`main.tex:5951, 6802`): `u ≤ v` in the
inverted model iff the dual intersection for `v` is contained in that for `u`. -/
theorem termInversion_modelLe_iff {C : Type u} {B : Type w} (dualAtoms : C → Set B)
    (u v : FreeSemilatSup C) :
    (⋂ c ∈ v.toSet, dualAtoms c) ⊆ (⋂ c ∈ u.toSet, dualAtoms c) ↔
      (invertedAtomizedModel dualAtoms).modelLe u v := by
  rw [AtomizedModel.modelLe_iff]
  refine ⟨fun h ξ hξ ↦ by_contra fun hnot ↦ ?_, fun h ξ hξ ↦ ?_⟩
  · exact (not_mem_inverted_termAtoms_iff dualAtoms u ξ).mpr
      (h ((not_mem_inverted_termAtoms_iff dualAtoms v ξ).mp hnot)) hξ
  · rw [← not_mem_inverted_termAtoms_iff] at hξ ⊢; exact fun hu ↦ hξ (h hu)

/-- Discriminant correspondence for `invertedAtomizedModel` (`main.tex:5951`). -/
theorem termInversion_discriminant {C : Type u} {B : Type w} (dualAtoms : C → Set B)
    (u v : FreeSemilatSup C) :
    (invertedAtomizedModel dualAtoms).discriminant u v =
      (⋂ c ∈ v.toSet, dualAtoms c) \ (⋂ c ∈ u.toSet, dualAtoms c) := by
  ext ξ
  simp only [AtomizedModel.mem_discriminant, Set.mem_sdiff,
    ← not_mem_inverted_termAtoms_iff, not_not, and_comm]

/-- The dual atom assignment for the Section 3.4 memorizing model (`main.tex:5940-5947`):
for each `r ∈ R.neg`, `r` belongs to `dualMemorizingDualAtoms R c` iff `R.posOnly` entails
`c ≤ r.2`. -/
def dualMemorizingDualAtoms {C : Type u} (R : RelSet C) (c : C) :
    Set {r : OrderRel C // r ∈ R.neg} :=
  {r | EntailsPos R.posOnly (FreeSemilatSup.singleton c, r.1.2)}

lemma dualMemorizingDualAtoms_def {C : Type u} (R : RelSet C) (c : C) :
    dualMemorizingDualAtoms R c =
      {r | EntailsPos R.posOnly (FreeSemilatSup.singleton c, r.1.2)} := by rfl

@[simp, grind =]
lemma mem_dualMemorizingDualAtoms {C : Type u} (R : RelSet C) (c : C)
    (r : {r : OrderRel C // r ∈ R.neg}) :
    r ∈ dualMemorizingDualAtoms R c ↔
      EntailsPos R.posOnly (FreeSemilatSup.singleton c, r.1.2) := by
  rw [dualMemorizingDualAtoms_def R, Set.mem_ofPred_eq]

/-- The dual-inversion memorizing model of `R` (`main.tex:5940-5962`), indexed by dual atoms
corresponding to the negative relations `R.neg`. -/
def dualMemorizingModel {C : Type u} (R : RelSet C) :
    AtomizedModel C {r : OrderRel C // r ∈ R.neg} :=
  invertedAtomizedModel (dualMemorizingDualAtoms R)

lemma dualMemorizingModel_def {C : Type u} (R : RelSet C) :
    dualMemorizingModel R = invertedAtomizedModel (dualMemorizingDualAtoms R) := by rfl

@[simp, grind =]
lemma dualMemorizingModel_constAtoms {C : Type u} (R : RelSet C) (c : C) :
    (dualMemorizingModel R).constAtoms c = {r | r ∉ dualMemorizingDualAtoms R c} := by
  rw [dualMemorizingModel_def R, invertedAtomizedModel_constAtoms]

private lemma evalTerm_le_iff_forall_mem {C : Type u} {S : Type v}
    [SemilatticeSup S] [OrderBot S] (eval : C → S) (t : FreeSemilatSup C) (x : S) :
    evalTerm eval t ≤ x ↔ ∀ c ∈ t, eval c ≤ x := by
  rw [evalTerm_def, FreeSemilatSup.lift_def, Finset.sup_le_iff]
  simp only [FreeSemilatSup.mem_toFinset]

private lemma entailsPos_singleton_iff {C : Type u} (R : RelSet C) (t s : FreeSemilatSup C) :
    EntailsPos R (t, s) ↔ ∀ c ∈ t, EntailsPos R (FreeSemilatSup.singleton c, s) := by
  simp only [EntailsPos_def, satisfiesPos_iff]
  refine ⟨fun h c hc S _ _ eval hsat ↦ ?_, fun h S _ _ eval hsat ↦ ?_⟩
  · rw [evalTerm_singleton]; exact (evalTerm_le_iff_forall_mem eval t _).mp (h S eval hsat) c hc
  · rw [evalTerm_le_iff_forall_mem]; intro c hc
    simpa [evalTerm_singleton] using h c hc S eval hsat

/-- The dual-inversion memorizing model `dualMemorizingModel R` satisfies all positive
relations `R.pos` (even without assuming `R.Consistent`). -/
theorem dualMemorizingModel_satisfies_pos {C : Type u} (R : RelSet C) :
    ∀ r ∈ R.pos, (dualMemorizingModel R).modelLe r.1 r.2 := by
  intro r hr
  rw [dualMemorizingModel_def, ← termInversion_modelLe_iff]
  intro ξ hξ
  simp only [Set.mem_iInter, FreeSemilatSup.mem_toSet, mem_dualMemorizingDualAtoms,
    EntailsPos_def, satisfiesPos_iff, evalTerm_singleton] at hξ ⊢
  intro d hd S _ _ eval hsat
  have hpos : evalTerm eval r.1 ≤ evalTerm eval r.2 := by
    have hsat' := hsat; rw [satisfiesRelSet_iff] at hsat'
    have := hsat'.1 r (by rw [RelSet.pos_posOnly]; exact hr)
    rwa [satisfiesPos_iff] at this
  exact ((evalTerm_le_iff_forall_mem eval r.1 _).mp le_rfl d hd).trans
    (hpos.trans ((evalTerm_le_iff_forall_mem eval r.2 _).mpr fun c hc ↦ hξ c hc S eval hsat))

/-- Characterization of order in `dualMemorizingModel R`: `a ≤ b` holds iff every negative
relation target entailed by `b` under `R.posOnly` is also entailed by `a` under `R.posOnly`. -/
theorem dualMemorizingModel_modelLe_iff {C : Type u} (R : RelSet C) (a b : FreeSemilatSup C) :
    (dualMemorizingModel R).modelLe a b ↔
      ∀ r ∈ R.neg, EntailsPos R.posOnly (b, r.2) → EntailsPos R.posOnly (a, r.2) := by
  rw [dualMemorizingModel_def R, ← termInversion_modelLe_iff]
  simp only [Set.subset_def, Set.mem_iInter, FreeSemilatSup.mem_toSet,
    mem_dualMemorizingDualAtoms, Subtype.forall, ← entailsPos_singleton_iff]

/-- When `R` is consistent, `dualMemorizingModel R` satisfies all positive and negative
relations of `R` (`main.tex:5954`). -/
theorem dualMemorizingModel_models_of_consistent {C : Type u} {R : RelSet C}
    (hR : R.Consistent) : (dualMemorizingModel R).Models R := by
  rw [AtomizedModel.models_iff]
  refine ⟨dualMemorizingModel_satisfies_pos R, fun r hr hle ↦ ?_⟩
  rw [dualMemorizingModel_modelLe_iff] at hle
  have hent : EntailsPos R.posOnly (r.1, r.2) :=
    hle r hr (by rw [EntailsPos_def]; intro S _ _ eval _; rw [satisfiesPos_iff])
  rw [RelSet.consistent_def] at hR; obtain ⟨S, _, _, eval, hsat⟩ := hR
  rw [satisfiesRelSet_iff] at hsat
  have hsatPos : SatisfiesRelSet eval R.posOnly := by
    rw [satisfiesRelSet_iff]
    exact ⟨fun p hp ↦ hsat.1 p (by rwa [RelSet.pos_posOnly] at hp),
      fun p hp ↦ False.elim (by rwa [RelSet.neg_posOnly] at hp)⟩
  have hneg := hsat.2 r hr; rw [satisfiesNeg_iff, ← satisfiesPos_iff] at hneg
  exact hneg (hent.elim eval hsatPos)

/-- Atom cardinality bound (`main.tex:5958`): `dualMemorizingModel R` uses at most `|R.neg|`
atoms. -/
theorem dualMemorizingModel_card_le {C : Type u} (R : RelSet C) :
    Nat.card {r : OrderRel C // r ∈ R.neg} ≤ Nat.card R.neg :=
  Nat.le_refl (Nat.card R.neg)

/-- **Section 3.4 Refutation** (`main.tex:5956, 5962`): On `C = Fin 3` with the single
negative relation `R = {¬(c₀ ≤ c₁)}`:
1. `R` is consistent;
2. `R` admits two atomized models `M₁, M₂` that are incomparable under `IsFreer`;
3. `R` has no global least-free bounded join-semilattice model;
4. `dualMemorizingModel R` satisfies `¬(c₂ ≤ c₁)` even though `R` does not entail `¬(c₂ ≤ c₁)`,
   refuting the claim at `main.tex:5956` that every relation not entailed to fail holds. -/
theorem leastFreeModel_nonexistence :
    let R : RelSet (Fin 3) := ⟨∅, {(FreeSemilatSup.singleton 0, FreeSemilatSup.singleton 1)}⟩
    R.Consistent ∧
    (∃ (M₁ M₂ : AtomizedModel (Fin 3) Unit),
      M₁.Models R ∧ M₂.Models R ∧
      ¬ IsFreer M₁.constAtoms M₂.constAtoms ∧ ¬ IsFreer M₂.constAtoms M₁.constAtoms) ∧
    (¬ ∃ (S : Type) (_ : SemilatticeSup S) (_ : OrderBot S) (eval : Fin 3 → S),
      SatisfiesRelSet eval R ∧
      ∀ (S' : Type) [SemilatticeSup S'] [OrderBot S'] (eval' : Fin 3 → S'),
        SatisfiesRelSet eval' R → IsFreer eval' eval) ∧
    (¬ (dualMemorizingModel R).modelLe (FreeSemilatSup.singleton 2)
        (FreeSemilatSup.singleton 1) ∧
      ∃ (S : Type) (_ : SemilatticeSup S) (_ : OrderBot S) (eval : Fin 3 → S),
        SatisfiesRelSet eval R ∧
        SatisfiesPos eval (FreeSemilatSup.singleton 2, FreeSemilatSup.singleton 1)) := by
  intro R
  let M₁ : AtomizedModel (Fin 3) Unit := ⟨fun c ↦ if c = 1 then ∅ else Set.univ⟩
  let M₂ : AtomizedModel (Fin 3) Unit := ⟨fun c ↦ if c = 0 then Set.univ else ∅⟩
  have hM₁ : M₁.Models R := by
    rw [AtomizedModel.models_iff]; refine ⟨fun _ h ↦ False.elim h, fun r hr h ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hr; subst hr
    simp only [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton, M₁] at h
    exact h (a := ()) (by simp)
  have hM₂ : M₂.Models R := by
    rw [AtomizedModel.models_iff]; refine ⟨fun _ h ↦ False.elim h, fun r hr h ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hr; subst hr
    simp only [AtomizedModel.modelLe_iff, AtomizedModel.termAtoms_singleton, M₂] at h
    exact h (a := ()) (by simp)
  have hnot12 : ¬ IsFreer M₁.constAtoms M₂.constAtoms := fun h ↦ by
    have h2 := (isFreer_iff_pos _ _).mp h (FreeSemilatSup.singleton 0)
      (FreeSemilatSup.singleton 2) (by simp [evalTerm_singleton, M₁])
    simp only [satisfiesPos_iff, evalTerm_singleton, M₂] at h2; exact h2 (a := ()) (by simp)
  have hnot21 : ¬ IsFreer M₂.constAtoms M₁.constAtoms := fun h ↦ by
    have h1 := (isFreer_iff_pos _ _).mp h (FreeSemilatSup.singleton 2)
      (FreeSemilatSup.singleton 1) (by simp [evalTerm_singleton, M₂])
    simp only [satisfiesPos_iff, evalTerm_singleton, M₁] at h1; exact h1 (a := ()) (by simp)
  have hnoleast :
      ¬ ∃ (S : Type) (_ : SemilatticeSup S) (_ : OrderBot S) (eval : Fin 3 → S),
        SatisfiesRelSet eval R ∧ ∀ (S' : Type) [SemilatticeSup S'] [OrderBot S']
          (eval' : Fin 3 → S'), SatisfiesRelSet eval' R → IsFreer eval' eval := by
    rintro ⟨S, _, _, eval, hsat, hleast⟩
    have h₁ := (isFreer_iff_pos _ _).mp
      (hleast (Set Unit) M₁.constAtoms ((AtomizedModel.models_def M₁ R) ▸ hM₁))
    have h₂ := (isFreer_iff_pos _ _).mp
      (hleast (Set Unit) M₂.constAtoms ((AtomizedModel.models_def M₂ R) ▸ hM₂))
    have h02 : eval 0 ≤ eval 2 := by
      simpa [evalTerm_singleton] using h₁ (FreeSemilatSup.singleton 0)
        (FreeSemilatSup.singleton 2) (by simp [evalTerm_singleton, M₁])
    have h21 : eval 2 ≤ eval 1 := by
      simpa [evalTerm_singleton] using h₂ (FreeSemilatSup.singleton 2)
        (FreeSemilatSup.singleton 1) (by simp [evalTerm_singleton, M₂])
    rw [satisfiesRelSet_iff] at hsat
    have hneg := hsat.2 (FreeSemilatSup.singleton 0, FreeSemilatSup.singleton 1) rfl
    rw [satisfiesNeg_iff, evalTerm_singleton, evalTerm_singleton] at hneg
    exact hneg (h02.trans h21)
  have hmem21 : ¬ (dualMemorizingModel R).modelLe
      (FreeSemilatSup.singleton 2) (FreeSemilatSup.singleton 1) := by
    rw [dualMemorizingModel_modelLe_iff]; intro h
    have hent21 := h (FreeSemilatSup.singleton 0, FreeSemilatSup.singleton 1) rfl
      (by rw [EntailsPos_def]; intro S _ _ eval _; rw [satisfiesPos_iff])
    have hsatM₁ : SatisfiesRelSet M₁.constAtoms R.posOnly := by
      rw [satisfiesRelSet_iff]
      exact ⟨fun _ h' ↦ False.elim (by rwa [RelSet.pos_posOnly] at h'),
        fun _ h' ↦ False.elim (by rwa [RelSet.neg_posOnly] at h')⟩
    have hpos := hent21.elim M₁.constAtoms hsatM₁
    simp only [satisfiesPos_iff, evalTerm_singleton, M₁] at hpos; exact hpos (a := ()) (by simp)
  refine ⟨M₁.models_implies_consistent hM₁, ⟨M₁, M₂, hM₁, hM₂, hnot12, hnot21⟩, hnoleast,
    hmem21, Set Unit, inferInstance, inferInstance, M₂.constAtoms,
    (AtomizedModel.models_def M₂ R) ▸ hM₂, by simp [evalTerm_singleton, M₂]⟩

/-! ### Section 2: Algorithm 6 (pinning generation) and Theorem 3 -/

/-- Finite-model pinning term $T_\phi = \bigodot \{ c \in C \mid \phi \notin {\bf GL}^a(c) \}$
generated by Algorithm 6 (`main.tex:7076-7087`). -/
noncomputable def finPinningTerm {C : Type u} {A : Type v} [Fintype C]
    (M : FinAtomizedModel C A) (φ : A) : FreeSemilatSup C :=
  let _ := Classical.propDecidable
  FreeSemilatSup.ofFinset (Finset.univ.filter fun c : C ↦ φ ∉ M.constAtoms c)

lemma finPinningTerm_def {C : Type u} {A : Type v} [Fintype C] (M : FinAtomizedModel C A)
    (φ : A) : finPinningTerm M φ =
      (let _ := Classical.propDecidable
       FreeSemilatSup.ofFinset (Finset.univ.filter fun c : C ↦ φ ∉ M.constAtoms c)) := by
  unfold finPinningTerm; rfl

/-- Agreement of the finite pinning term from Algorithm 6 with `pinningTerm`. -/
theorem finPinningTerm_eq_pinningTerm {C : Type u} {A : Type v} [Fintype C]
    (M : FinAtomizedModel C A) (φ : A) :
    finPinningTerm M φ = pinningTerm M.toAtomizedModel φ := by
  classical
  rw [FreeSemilatSup.ext_mem_iff]; intro c
  simp [finPinningTerm_def M, FreeSemilatSup.mem_ofFinset, mem_pinningTerm_iff]

/-- Finite set of negative pinning relations generated by Algorithm 6
(`main.tex:7076-7087`). -/
noncomputable def finPinningFinset {C : Type u} {A : Type v} [Fintype C]
    (M : FinAtomizedModel C A) : Finset (OrderRel C) :=
  let _ := Classical.propDecidable
  let _ := Classical.decEq (OrderRel C)
  M.atoms.biUnion fun φ ↦
    (Finset.univ.filter fun c : C ↦ φ ∈ M.constAtoms c).image fun c ↦
      (FreeSemilatSup.singleton c, finPinningTerm M φ)

lemma finPinningFinset_def {C : Type u} {A : Type v} [Fintype C] (M : FinAtomizedModel C A) :
    finPinningFinset M =
      (let _ := Classical.propDecidable
       let _ := Classical.decEq (OrderRel C)
       M.atoms.biUnion fun φ ↦
         (Finset.univ.filter fun c : C ↦ φ ∈ M.constAtoms c).image fun c ↦
           (FreeSemilatSup.singleton c, finPinningTerm M φ)) := by
  unfold finPinningFinset; rfl

/-- Pinning relation set generated by Algorithm 6 (Appendix C, `main.tex:7076-7087`) on a finite
atomized model `M`. -/
noncomputable def finPinningRelSet {C : Type u} {A : Type v} [Fintype C]
    (M : FinAtomizedModel C A) : RelSet C where
  pos := ∅
  neg := (finPinningFinset M : Set (OrderRel C))

lemma finPinningRelSet_def {C : Type u} {A : Type v} [Fintype C] (M : FinAtomizedModel C A) :
    finPinningRelSet M = ⟨∅, (finPinningFinset M : Set (OrderRel C))⟩ := by rfl

@[simp, grind =]
lemma finPinningRelSet_pos {C : Type u} {A : Type v} [Fintype C] (M : FinAtomizedModel C A) :
    (finPinningRelSet M).pos = ∅ := by rw [finPinningRelSet_def M]

@[simp, grind =]
lemma mem_finPinningRelSet_neg {C : Type u} {A : Type v} [Fintype C]
    {M : FinAtomizedModel C A} {r : OrderRel C} :
    r ∈ (finPinningRelSet M).neg ↔
      ∃ φ ∈ M.atoms, ∃ c : C, φ ∈ M.constAtoms c ∧
        r = (FreeSemilatSup.singleton c, finPinningTerm M φ) := by
  rw [finPinningRelSet_def, Finset.mem_coe, finPinningFinset_def]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨φ, hφ, c, hc, hr⟩ ↦ ⟨φ, hφ, c, hc, hr.symm⟩,
    fun ⟨φ, hφ, c, hc, hr⟩ ↦ ⟨φ, hφ, c, hc, hr.symm⟩⟩

/-- Algorithm 6's `finPinningRelSet M` equals `pinningRelSet M.toAtomizedModel M.atoms`. -/
theorem finPinningRelSet_eq_pinningRelSet {C : Type u} {A : Type v} [Fintype C]
    (M : FinAtomizedModel C A) :
    finPinningRelSet M = pinningRelSet M.toAtomizedModel (M.atoms : Set A) := by
  ext r <;> simp [finPinningTerm_eq_pinningTerm M]

/-- **Theorem 3(ii)** (Appendix B, `main.tex:6830, 6837`, `label: pinningFree`): Every negative
order relation of `M` is entailed by the pinning relations `pinningRelSet M atoms`, provided every
atom occurring in `M` belongs to `atoms`. -/
theorem pinningFree_neg {C : Type u} {A : Type v} {S : Type w}
    [Finite C] [SemilatticeSup S] [OrderBot S]
    {M : AtomizedModel C A} {atoms : Set A} (hcov : ∀ c : C, M.constAtoms c ⊆ atoms)
    {eval : C → S} (hsat : SatisfiesRelSet eval (pinningRelSet M atoms))
    {a b : FreeSemilatSup C} (hne : ¬ M.modelLe a b) : SatisfiesNeg eval (a, b) := by
  rw [AtomizedModel.not_modelLe_iff_discriminant_nonempty] at hne; obtain ⟨φ, hφ⟩ := hne
  rw [AtomizedModel.mem_discriminant, AtomizedModel.mem_termAtoms] at hφ
  rcases hφ with ⟨⟨c, hc, hφc⟩, hφb⟩; rw [satisfiesRelSet_iff] at hsat
  have hneg := hsat.2 _ (mem_pinningRelSet_neg.mpr ⟨φ, hcov c hφc, c, hφc, rfl⟩)
  rw [satisfiesNeg_iff] at hneg ⊢; intro hle
  exact hneg ((evalTerm_mono eval (FreeSemilatSup.singleton_le_iff.mpr hc)).trans
    (hle.trans (evalTerm_mono eval (le_pinningTerm_of_not_mem_termAtoms hφb))))

/-- **Theorem 3(i)** (Appendix B, `main.tex:6828, 6837`, `label: pinningFree`): Any bounded
join-semilattice `(S, eval)` satisfying `pinningRelSet M atoms` satisfies only positive relations
already valid in `M`. -/
theorem pinningFree_pos {C : Type u} {A : Type v} {S : Type w}
    [Finite C] [SemilatticeSup S] [OrderBot S]
    {M : AtomizedModel C A} {atoms : Set A} (hcov : ∀ c : C, M.constAtoms c ⊆ atoms)
    {eval : C → S} (hsat : SatisfiesRelSet eval (pinningRelSet M atoms))
    {a b : FreeSemilatSup C} (hpos : SatisfiesPos eval (a, b)) : M.modelLe a b := by
  by_contra hne
  have hneg := pinningFree_neg hcov hsat hne
  rw [satisfiesNeg_iff, ← satisfiesPos_iff] at hneg; exact hneg hpos

/-- **Theorem 3(iii)** (Appendix B, `main.tex:6832, 6839`, `label: pinningFree`): If an atomized
model `N` satisfies `pinningRelSet M atoms` and `φ ∈ atoms` appears in `M`, then `N` contains an
active atom `η` over which `φ` is at least as large (`∀ d, η ∈ N.constAtoms d →
φ ∈ M.constAtoms d`). -/
theorem pinningFree_atomLarger {C : Type u} {A : Type v} {A' : Type w} [Finite C]
    {M : AtomizedModel C A} {N : AtomizedModel C A'} {atoms : Set A}
    (hN : N.Models (pinningRelSet M atoms)) {φ : A} (hφ : φ ∈ atoms)
    (hactive : ∃ c : C, φ ∈ M.constAtoms c) :
    ∃ η : A', (∃ d : C, η ∈ N.constAtoms d) ∧
      ∀ d : C, η ∈ N.constAtoms d → φ ∈ M.constAtoms d := by
  obtain ⟨c, hφc⟩ := hactive; rw [AtomizedModel.models_iff] at hN
  have hnotle := hN.2 _ (mem_pinningRelSet_neg.mpr ⟨φ, hφ, c, hφc, rfl⟩)
  obtain ⟨η, hη⟩ := (AtomizedModel.not_modelLe_iff_discriminant_nonempty _ _ _).mp hnotle
  rw [AtomizedModel.mem_discriminant, AtomizedModel.termAtoms_singleton] at hη
  refine ⟨η, ⟨c, hη.1⟩, fun d hd ↦ by_contra fun hnot ↦ hη.2 ?_⟩
  rw [AtomizedModel.mem_termAtoms]; exact ⟨d, mem_pinningTerm_iff.mpr hnot, hd⟩

/-- **Theorem 3(iv)** (Appendix B, `main.tex:6834, 6837`, `label: pinningFree`): Every model
`(S, eval)` satisfying `pinningRelSet M atoms` is as free or freer than `M`. -/
theorem pinningFree_isFreer {C : Type u} {A : Type v} {S : Type w}
    [Finite C] [SemilatticeSup S] [OrderBot S]
    {M : AtomizedModel C A} {atoms : Set A} (hcov : ∀ c : C, M.constAtoms c ⊆ atoms)
    {eval : C → S} (hsat : SatisfiesRelSet eval (pinningRelSet M atoms)) :
    IsFreer eval M.constAtoms := by
  rw [IsFreer_def]; intro a b hneg
  rw [satisfiesNeg_iff, ← satisfiesPos_iff, ← AtomizedModel.modelLe_iff_satisfiesPos] at hneg
  exact pinningFree_neg hcov hsat hneg

/-- Combined finite-model corollary of Theorem 3 (Appendix B, `main.tex:6825-6840`,
`label: pinningFree`) for Algorithm 6's `finPinningRelSet M`. -/
theorem finPinningFree {C : Type u} {A : Type v} {S : Type w}
    [Fintype C] [SemilatticeSup S] [OrderBot S]
    (M : FinAtomizedModel C A) {eval : C → S}
    (hsat : SatisfiesRelSet eval (finPinningRelSet M)) :
    (∀ a b : FreeSemilatSup C, SatisfiesPos eval (a, b) → M.toAtomizedModel.modelLe a b) ∧
    (∀ a b : FreeSemilatSup C, ¬ M.toAtomizedModel.modelLe a b → SatisfiesNeg eval (a, b)) ∧
    IsFreer eval M.toAtomizedModel.constAtoms := by
  rw [finPinningRelSet_eq_pinningRelSet] at hsat
  have hcov : ∀ c : C, M.toAtomizedModel.constAtoms c ⊆ (M.atoms : Set A) := fun c φ hφ ↦ by
    rw [FinAtomizedModel.toAtomizedModel_constAtoms] at hφ; exact M.subset_atoms c hφ
  exact ⟨fun _ _ ↦ pinningFree_pos hcov hsat, fun _ _ ↦ pinningFree_neg hcov hsat,
    pinningFree_isFreer hcov hsat⟩

/-! ### Section 3: Theorem 4 (Appendix B) and Horn corollary (Section 2.9) -/

/-- Disjoint-sum atomized model on `A₁ ⊕ A₂` combining `M₁` and `M₂` (`main.tex:6849`). -/
def disjointSumModel {C : Type u} {A₁ : Type v} {A₂ : Type w}
    (M₁ : AtomizedModel C A₁) (M₂ : AtomizedModel C A₂) : AtomizedModel C (A₁ ⊕ A₂) where
  constAtoms c := {x | x.elim (· ∈ M₁.constAtoms c) (· ∈ M₂.constAtoms c)}

lemma disjointSumModel_def {C : Type u} {A₁ : Type v} {A₂ : Type w}
    (M₁ : AtomizedModel C A₁) (M₂ : AtomizedModel C A₂) :
    disjointSumModel M₁ M₂ =
      ⟨fun c ↦ {x | x.elim (· ∈ M₁.constAtoms c) (· ∈ M₂.constAtoms c)}⟩ := by
  unfold disjointSumModel; rfl

@[simp, grind =]
lemma mem_disjointSumModel_constAtoms {C : Type u} {A₁ : Type v} {A₂ : Type w}
    (M₁ : AtomizedModel C A₁) (M₂ : AtomizedModel C A₂) (c : C) (x : A₁ ⊕ A₂) :
    x ∈ (disjointSumModel M₁ M₂).constAtoms c ↔
      x.elim (· ∈ M₁.constAtoms c) (· ∈ M₂.constAtoms c) := by
  rw [disjointSumModel_def, Set.mem_ofPred_eq]

lemma disjointSumModel_termAtoms_inl {C : Type u} {A₁ : Type v} {A₂ : Type w}
    (M₁ : AtomizedModel C A₁) (M₂ : AtomizedModel C A₂) (t : FreeSemilatSup C) (a : A₁) :
    Sum.inl a ∈ (disjointSumModel M₁ M₂).termAtoms t ↔ a ∈ M₁.termAtoms t := by simp

lemma disjointSumModel_termAtoms_inr {C : Type u} {A₁ : Type v} {A₂ : Type w}
    (M₁ : AtomizedModel C A₁) (M₂ : AtomizedModel C A₂) (t : FreeSemilatSup C) (b : A₂) :
    Sum.inr b ∈ (disjointSumModel M₁ M₂).termAtoms t ↔ b ∈ M₂.termAtoms t := by simp

/-- Inclusion in `disjointSumModel M₁ M₂` holds iff it holds in both `M₁` and `M₂`. -/
theorem disjointSumModel_modelLe_iff {C : Type u} {A₁ : Type v} {A₂ : Type w}
    (M₁ : AtomizedModel C A₁) (M₂ : AtomizedModel C A₂) (a b : FreeSemilatSup C) :
    (disjointSumModel M₁ M₂).modelLe a b ↔ M₁.modelLe a b ∧ M₂.modelLe a b := by
  simp only [AtomizedModel.modelLe_iff, Set.subset_def]
  refine ⟨fun h ↦ ⟨fun x hx ↦ (disjointSumModel_termAtoms_inl M₁ M₂ b x).mp
        (h (Sum.inl x) ((disjointSumModel_termAtoms_inl M₁ M₂ a x).mpr hx)),
      fun y hy ↦ (disjointSumModel_termAtoms_inr M₁ M₂ b y).mp
        (h (Sum.inr y) ((disjointSumModel_termAtoms_inr M₁ M₂ a y).mpr hy))⟩,
    fun ⟨h₁, h₂⟩ x hx ↦ ?_⟩
  cases x with
  | inl a₁ => rw [disjointSumModel_termAtoms_inl] at hx ⊢; exact h₁ a₁ hx
  | inr a₂ => rw [disjointSumModel_termAtoms_inr] at hx ⊢; exact h₂ a₂ hx

/-- **Theorem 4 Counterexample** (Appendix B, `main.tex:6845-6849`): The literal statement of
Theorem 4 omits consistency of `¬p ∧ R`: over `C = Fin 4` with `R = {(c₀, c₁)}`, `p = (c₀, c₁)`,
and `q = (c₂, c₃)`, `R` is consistent and `¬p ∧ R ⇒ q` holds vacuously, yet `R ⊭ q`. -/
theorem positiveEntail_literal_counterexample :
    ∃ (R : RelSet (Fin 4)) (p q : OrderRel (Fin 4)),
      R.Consistent ∧ EntailsPos ⟨R.pos, insert p R.neg⟩ q ∧ ¬ EntailsPos R q := by
  let p : OrderRel (Fin 4) := (FreeSemilatSup.singleton 0, FreeSemilatSup.singleton 1)
  let q : OrderRel (Fin 4) := (FreeSemilatSup.singleton 2, FreeSemilatSup.singleton 3)
  let R : RelSet (Fin 4) := ⟨{p}, ∅⟩
  let M : AtomizedModel (Fin 4) Unit := ⟨fun c ↦ if c = 2 then Set.univ else ∅⟩
  have hM : M.Models R := by
    rw [AtomizedModel.models_iff]; refine ⟨fun r hr ↦ ?_, fun _ h ↦ False.elim h⟩
    rw [Set.mem_singleton_iff] at hr; subst hr; simp [AtomizedModel.modelLe_iff, M, p]
  refine ⟨R, p, q, M.models_implies_consistent hM, ?_, fun hent ↦ ?_⟩
  · rw [EntailsPos_def]; intro S _ _ eval hsat; rw [satisfiesRelSet_iff] at hsat
    have hp := hsat.2 p (Set.mem_insert p R.neg)
    rw [satisfiesNeg_iff, ← satisfiesPos_iff] at hp; exact False.elim (hp (hsat.1 p rfl))
  · have hq := hent.elim M.constAtoms ((AtomizedModel.models_def M R) ▸ hM)
    simp only [satisfiesPos_iff, evalTerm_singleton, M, q] at hq; exact hq (a := ()) (by simp)

private lemma idealAtomizedModel_modelLe_iff {C : Type u} {S : Type v}
    [SemilatticeSup S] [OrderBot S] (eval : C → S) (q : OrderRel C) :
    (idealAtomizedModel eval).modelLe q.1 q.2 ↔ SatisfiesPos eval q := by
  rw [AtomizedModel.modelLe_iff, idealAtomizedModel_termAtoms, idealAtomizedModel_termAtoms,
    idealAtomSet_subset_iff, satisfiesPos_iff]

private lemma entailsPos_disjointSum_aux {C : Type u} {S : Type v}
    [SemilatticeSup S] [OrderBot S] {R R' : RelSet C} {q : OrderRel C}
    (hcons : R'.Consistent) (hpos_sub : R'.pos ⊆ R.pos) (hent : EntailsPos R' q)
    {eval : C → S} (hpos : ∀ r ∈ R.pos, SatisfiesPos eval r) : SatisfiesPos eval q := by
  by_contra hnotq
  obtain ⟨A₁, M₁, hM₁⟩ := (RelSet.consistent_iff_exists_atomizedModel _).mp hcons
  let M₂ := idealAtomizedModel eval
  let M₃ := disjointSumModel M₁ M₂
  have hM₃ : M₃.Models R' := by
    rw [AtomizedModel.models_iff] at hM₁ ⊢; simp only [M₃, disjointSumModel_modelLe_iff]
    exact ⟨fun r hr ↦ ⟨hM₁.1 r hr, (idealAtomizedModel_modelLe_iff eval r).mpr
      (hpos r (hpos_sub hr))⟩, fun r hr hle ↦ hM₁.2 r hr hle.1⟩
  have hq₃ := hent.elim M₃.constAtoms ((AtomizedModel.models_def M₃ _) ▸ hM₃)
  rw [← AtomizedModel.modelLe_iff_satisfiesPos, disjointSumModel_modelLe_iff,
    idealAtomizedModel_modelLe_iff] at hq₃
  exact hnotq hq₃.2

/-- **Theorem 4 (repaired)** (Appendix B, `main.tex:6845-6849`, `label: positiveEntail`):
Assuming `¬p ∧ R` is consistent, if `¬p ∧ R ⇒ q` then `R ⇒ q`, proved via the disjoint-sum
atomization `M₁ ⊕ M₂` (`main.tex:6849`). -/
theorem positiveEntail_repair {C : Type u} {R : RelSet C} {p q : OrderRel C}
    (hcons : (⟨R.pos, insert p R.neg⟩ : RelSet C).Consistent)
    (hent : EntailsPos ⟨R.pos, insert p R.neg⟩ q) : EntailsPos R q := by
  rw [EntailsPos_def]; intro S _ _ eval hsat
  rw [satisfiesRelSet_iff] at hsat
  exact entailsPos_disjointSum_aux hcons Set.Subset.rfl hent hsat.1

/-- **Positive-only / Horn Corollary (`main.tex:5686`)**: Any positive relation entailed by a
consistent relation set `R` is already entailed by its positive part `R.posOnly`. -/
theorem entailsPos_posOnly_of_consistent {C : Type u} {R : RelSet C} {q : OrderRel C}
    (hcons : R.Consistent) (hent : EntailsPos R q) : EntailsPos R.posOnly q := by
  rw [EntailsPos_def]; intro S _ _ eval hsat
  rw [satisfiesRelSet_iff] at hsat
  exact entailsPos_disjointSum_aux hcons Set.Subset.rfl hent
    fun r hr ↦ hsat.1 r (by rw [RelSet.pos_posOnly]; exact hr)

/-! ### Section 4: Algorithms 1 & 2 step invariants and Theorem 7 -/

private lemma reflTransGen_map {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hf : ∀ a b, r₁ a b → r₂ (f a) (f b)) {x y : α}
    (h : Relation.ReflTransGen r₁ x y) : Relation.ReflTransGen r₂ (f x) (f y) := by
  induction h with | refl => exact .refl | tail _ hab ih => exact .tail ih (hf _ _ hab)

private lemma reflTransGen_closed_iff {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hinj : Function.Injective f) (hf : ∀ a b, r₁ a b → r₂ (f a) (f b))
    (hclosed : ∀ a b', r₂ (f a) b' → ∃ b, b' = f b ∧ r₁ a b) {x y : α} :
    Relation.ReflTransGen r₂ (f x) (f y) ↔ Relation.ReflTransGen r₁ x y := by
  refine ⟨fun h ↦ ?_, reflTransGen_map f hf⟩
  have hex : ∀ w, Relation.ReflTransGen r₂ (f x) w →
      ∃ z, w = f z ∧ Relation.ReflTransGen r₁ x z := fun w hw ↦ by
    induction hw with
    | refl => exact ⟨x, rfl, .refl⟩
    | @tail _ b _ hab ih =>
      rcases ih with ⟨a₀, rfl, ha₀⟩; rcases hclosed a₀ b hab with ⟨b₀, rfl, hab₀⟩
      exact ⟨b₀, rfl, .tail ha₀ hab₀⟩
  rcases hex (f y) h with ⟨y₀, hy₀, hxy₀⟩; cases hinj hy₀; exact hxy₀

private lemma reflTransGen_source_iff {β : Type*} {r : β → β → Prop} {s t y : β}
    (hstep : r s t) (hout : ∀ z, r s z → z = t) (hne : y ≠ s) :
    Relation.ReflTransGen r s y ↔ Relation.ReflTransGen r t y := by
  refine ⟨fun h ↦ ?_, .head hstep⟩
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hne rfl) | @head _ z hsz hzy => rwa [hout z hsz] at hzy

private lemma reflTransGen_sink_iff {β : Type*} {r : β → β → Prop} {s t x : β}
    (hstep : r s t) (hin : ∀ z, r z t → z = s) (hne : x ≠ t) :
    Relation.ReflTransGen r x t ↔ Relation.ReflTransGen r x s := by
  refine ⟨fun h ↦ ?_, fun h ↦ .tail h hstep⟩
  cases h with
  | refl => exact False.elim (hne rfl) | @tail z _ hxz hzt => rwa [hin z hzt] at hxz

private lemma reflTransGen_sink_ext_iff {α β : Type*} {r₁ : α → α → Prop} {r₂ : β → β → Prop}
    (f : α → β) (hinj : Function.Injective f) (sink : β) (hsink : ∀ a, f a ≠ sink)
    (hf : ∀ a b, r₁ a b → r₂ (f a) (f b))
    (hclosed : ∀ a b', r₂ (f a) b' → b' = sink ∨ ∃ b, b' = f b ∧ r₁ a b)
    (hnout : ∀ w, ¬ r₂ sink w) {x y : α} :
    Relation.ReflTransGen r₂ (f x) (f y) ↔ Relation.ReflTransGen r₁ x y := by
  refine ⟨fun h ↦ ?_, reflTransGen_map f hf⟩
  have hex : ∀ w, Relation.ReflTransGen r₂ (f x) w →
      w = sink ∨ ∃ z, w = f z ∧ Relation.ReflTransGen r₁ x z := fun w hw ↦ by
    induction hw with
    | refl => exact Or.inr ⟨x, rfl, .refl⟩
    | @tail _ b _ hab ih =>
      rcases ih with rfl | ⟨a₀, rfl, ha₀⟩
      · exact False.elim (hnout b hab)
      · rcases hclosed a₀ b hab with rfl | ⟨b₀, rfl, hab₀⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨b₀, rfl, .tail ha₀ hab₀⟩
  rcases hex (f y) h with hbad | ⟨y₀, hy₀, hxy₀⟩
  · exact False.elim (hsink y hbad)
  · cases hinj hy₀; exact hxy₀

/-- Lift a master vertex along an atom map `f : A → A'`. -/
@[expose]
def liftMasterAtom {C : Type u} {A : Type v} {A' : Type*} (f : A → A') :
    MasterVertex C A → MasterVertex C A'
  | .term t => .term t
  | .atom a => .atom (f a)

@[simp, grind =]
lemma liftMasterAtom_term {C : Type u} {A : Type v} {A' : Type*} (f : A → A')
    (t : FreeSemilatSup C) : liftMasterAtom f (.term t) = .term t := rfl

@[simp, grind =]
lemma liftMasterAtom_const {C : Type u} {A : Type v} {A' : Type*} (f : A → A') (c : C) :
    liftMasterAtom f (.const c) = .const c := by
  rw [MasterVertex.const_def, MasterVertex.const_def, liftMasterAtom_term]

@[simp, grind =]
lemma liftMasterAtom_atom {C : Type u} {A : Type v} {A' : Type*} (f : A → A') (a : A) :
    liftMasterAtom (C := C) f (.atom a) = .atom (f a) := rfl

lemma liftMasterAtom_injective {C : Type u} {A : Type v} {A' : Type*} {f : A → A'}
    (hf : Function.Injective f) : Function.Injective (liftMasterAtom (C := C) f) := by
  rintro (t₁ | a₁) (t₂ | a₂) h
  · cases h; rfl
  · cases h
  · cases h
  · injection h with h'; exact congrArg MasterVertex.atom (hf h')

/-- Lift a dual vertex along master-atom map `f : A → A'` and dual-atom map `g : B → B'`. -/
@[expose]
def liftDualAtom {C : Type u} {A : Type v} {A' : Type*} {B : Type w} {B' : Type*}
    (f : A → A') (g : B → B') : DualVertex C A B → DualVertex C A' B'
  | .dual x => .dual (liftMasterAtom f x)
  | .atom b => .atom (g b)

@[simp, grind =]
lemma liftDualAtom_dual {C : Type u} {A : Type v} {A' : Type*} {B : Type w} {B' : Type*}
    (f : A → A') (g : B → B') (x : MasterVertex C A) :
    liftDualAtom f g (.dual x) = .dual (liftMasterAtom f x) := rfl

@[simp, grind =]
lemma liftDualAtom_atom {C : Type u} {A : Type v} {A' : Type*} {B : Type w} {B' : Type*}
    (f : A → A') (g : B → B') (b : B) :
    liftDualAtom (C := C) (A := A) (A' := A') f g (.atom b) = .atom (g b) := rfl

lemma liftDualAtom_injective {C : Type u} {A : Type v} {A' : Type*} {B : Type w} {B' : Type*}
    {f : A → A'} {g : B → B'} (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (liftDualAtom (C := C) f g) := by
  rintro (x₁ | b₁) (x₂ | b₂) h
  · injection h with h'; exact congrArg DualVertex.dual (liftMasterAtom_injective hf h')
  · cases h
  · cases h
  · injection h with h'; exact congrArg DualVertex.atom (hg h')

private lemma isValid_of_same_master {C : Type u} {A : Type v} {B B' : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) {S' : AlgebraGraphSystem C A B'}
    (hm : S'.masterGraph = S.masterGraph)
    (hrev : ∀ x y : MasterVertex C A, S.masterGraph.Adj x y → S'.dReach (.dual y) (.dual x)) :
    S'.IsValid where
  const_to_term c t hc := by
    rw [AlgebraGraphSystem.mReach_def, hm]
    simpa [AlgebraGraphSystem.mReach_def] using hS.const_to_term c t hc
  atom_to_term_iff φ t := by
    have hm' : ∀ x y, S'.mReach x y ↔ S.mReach x y := fun x y ↦ by
      rw [AlgebraGraphSystem.mReach_def, AlgebraGraphSystem.mReach_def, hm]
    simpa only [hm'] using hS.atom_to_term_iff φ t
  reverse_edge x y hxy := hrev x y (hm ▸ hxy)

/-- Algorithm 1 (Appendix C, `main.tex:6963-6964`): introduce a fresh dual atom `none : Option B`
with edge `.atom none → liftDualAtom id some h`. -/
def addDualAtomToDualConst {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (h : DualVertex C A B) :
    AlgebraGraphSystem C A (Option B) where
  masterGraph := S.masterGraph
  dualGraph := ⟨fun u v ↦
    (∃ u₀ v₀, u = liftDualAtom id some u₀ ∧ v = liftDualAtom id some v₀ ∧
      S.dualGraph.Adj u₀ v₀) ∨
    (u = .atom none ∧ v = liftDualAtom id some h)⟩

lemma addDualAtomToDualConst_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (h : DualVertex C A B) :
    addDualAtomToDualConst S h = ⟨S.masterGraph, ⟨fun u v ↦
      (∃ u₀ v₀, u = liftDualAtom id some u₀ ∧ v = liftDualAtom id some v₀ ∧
        S.dualGraph.Adj u₀ v₀) ∨
      (u = .atom none ∧ v = liftDualAtom id some h)⟩⟩ := by rfl

private lemma dReach_addDualAtom_some_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (h u v : DualVertex C A B) :
    (addDualAtomToDualConst S h).dReach (liftDualAtom id some u) (liftDualAtom id some v) ↔
      S.dReach u v := by
  rw [AlgebraGraphSystem.dReach_def, AlgebraGraphSystem.dReach_def]
  have hinj := liftDualAtom_injective (C := C) (A := A) (A' := A)
    Function.injective_id (Option.some_injective B)
  refine reflTransGen_closed_iff (liftDualAtom id some) hinj
    (fun a b hab ↦ by rw [addDualAtomToDualConst_def]; exact Or.inl ⟨a, b, rfl, rfl, hab⟩)
    fun a _ hab ↦ ?_
  rw [addDualAtomToDualConst_def] at hab
  rcases hab with ⟨u₀, v₀, hu₀, rfl, huv₀⟩ | ⟨hbad, _⟩
  · cases hinj hu₀; exact ⟨v₀, rfl, huv₀⟩
  · cases a <;> cases hbad

theorem addDualAtomToDualConst_isValid {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (h : DualVertex C A B) :
    (addDualAtomToDualConst S h).IsValid :=
  isValid_of_same_master hS (by rw [addDualAtomToDualConst_def]) fun x y hxy ↦ by
    have hdx : liftDualAtom id (some : B → Option B) (.dual y) = .dual y := by cases y <;> rfl
    have hdy : liftDualAtom id (some : B → Option B) (.dual x) = .dual x := by cases x <;> rfl
    rw [← hdx, ← hdy]
    exact (dReach_addDualAtom_some_iff S h (.dual y) (.dual x)).mpr (hS.reverse_edge x y hxy)

private lemma dReach_addDualAtom_none_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (h v : DualVertex C A B) :
    (addDualAtomToDualConst S h).dReach (.atom none) (liftDualAtom id some v) ↔ S.dReach h v := by
  rw [AlgebraGraphSystem.dReach_def]
  have hne : liftDualAtom id (some : B → Option B) v ≠ .atom none := by cases v <;> simp
  rw [reflTransGen_source_iff (t := liftDualAtom id some h) ?_ ?_ hne]
  · rw [← AlgebraGraphSystem.dReach_def]; exact dReach_addDualAtom_some_iff S h h v
  · rw [addDualAtomToDualConst_def]; exact Or.inr ⟨rfl, rfl⟩
  · intro z hz; rw [addDualAtomToDualConst_def] at hz
    rcases hz with ⟨u₀, _, hu₀, _, _⟩ | ⟨_, rfl⟩
    · cases u₀ <;> cases hu₀
    · rfl

/-- **Algorithm 1 Invariant (`addDualAtomToDualConst`)**: Adding a fresh dual atom `none` to
`M*` preserves membership of every existing dual atom `ζ` in every trace `Tr x`. -/
theorem negTrace_step_preserves_dualAtom {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (h : DualVertex C A B) (x : MasterVertex C A) (ζ : B) :
    some ζ ∈ (addDualAtomToDualConst S h).trace x ↔ ζ ∈ S.trace x := by
  simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
    AlgebraGraphSystem.mem_dualGLa]
  have hGLa : ∀ φ : A,
      (addDualAtomToDualConst S h).mReach (.atom φ) x ↔ S.mReach (.atom φ) x := fun φ ↦ by
    rw [AlgebraGraphSystem.mReach_def, AlgebraGraphSystem.mReach_def, addDualAtomToDualConst_def]
  have hd : ∀ φ : A, (addDualAtomToDualConst S h).dReach (.atom (some ζ)) (.dual (.atom φ)) ↔
      S.dReach (.atom ζ) (.dual (.atom φ)) := fun φ ↦
    dReach_addDualAtom_some_iff S h (.atom ζ) (.dual (.atom φ))
  simp only [hGLa, hd]

/-- Adding a fresh dual atom preserves every negative trace constraint already satisfied in `S`.
-/
theorem negTrace_step_preserves_dualAtom_neg {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (h : DualVertex C A B) {r : OrderRel C}
    (hr : ¬ (S.trace (.term r.2) ⊆ S.trace (.term r.1))) :
    ¬ ((addDualAtomToDualConst S h).trace (.term r.2) ⊆
      (addDualAtomToDualConst S h).trace (.term r.1)) := by
  rw [Set.not_subset] at hr ⊢; obtain ⟨ζ, hζ2, hζ1⟩ := hr
  exact ⟨some ζ, (negTrace_step_preserves_dualAtom S h _ ζ).mpr hζ2,
    fun hmem ↦ hζ1 ((negTrace_step_preserves_dualAtom S h _ ζ).mp hmem)⟩

/-- When `h` reaches `[b]` in `S`, the fresh dual atom `none` enters `trace (.term b)`. -/
theorem none_mem_trace_addDualAtomToDualConst {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) {h : DualVertex C A B}
    {b : FreeSemilatSup C} (hb : S.dReach h (.dual (.term b))) :
    none ∈ (addDualAtomToDualConst S h).trace (.term b) := by
  apply (addDualAtomToDualConst S h).dualGLa_subset_trace (addDualAtomToDualConst_isValid hS h)
  rw [AlgebraGraphSystem.mem_dualGLa]
  exact (dReach_addDualAtom_none_iff S h (.dual (.term b))).mpr hb

/-- The set of strongly discriminant constants (`main.tex:6970-6981`): constants `c ∈ GLc(a)`
whose dual `[c]` lies outside `GU(ζ)` for some dual atom `ζ ∈ Tr(b)`. -/
def stronglyDiscriminantConsts {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) : Set C :=
  {c : C | c ∈ S.GLc (.term a) ∧ ∃ ζ ∈ S.trace (.term b), .dual (.const c) ∉ S.dualGU (.atom ζ)}

lemma stronglyDiscriminantConsts_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) :
    stronglyDiscriminantConsts S a b = {c : C | c ∈ S.GLc (.term a) ∧
      ∃ ζ ∈ S.trace (.term b), .dual (.const c) ∉ S.dualGU (.atom ζ)} := by rfl

@[simp, grind =]
lemma mem_stronglyDiscriminantConsts {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) {a b : FreeSemilatSup C} {c : C} :
    c ∈ stronglyDiscriminantConsts S a b ↔
      c ∈ S.GLc (.term a) ∧ ∃ ζ ∈ S.trace (.term b), .dual (.const c) ∉ S.dualGU (.atom ζ) := by
  rw [stronglyDiscriminantConsts_def S, Set.mem_ofPred_eq]

/-- `findStronglyDiscriminantConstant(a, b)` from Algorithm 1 (`main.tex:6970-6981`), returning a
strongly discriminant constant `c` if one exists and `none` otherwise. -/
noncomputable def findStronglyDiscriminantConstant {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) : Option C :=
  let _ := Classical.propDecidable
  if h : (stronglyDiscriminantConsts S a b).Nonempty then some h.choose else none

lemma findStronglyDiscriminantConstant_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) :
    findStronglyDiscriminantConstant S a b =
      (let _ := Classical.propDecidable
       if h : (stronglyDiscriminantConsts S a b).Nonempty then some h.choose else none) := by
  unfold findStronglyDiscriminantConstant; rfl

theorem findStronglyDiscriminantConstant_eq_some {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C} {c : C}
    (hc : findStronglyDiscriminantConstant S a b = some c) :
    c ∈ stronglyDiscriminantConsts S a b := by
  rw [findStronglyDiscriminantConstant_def] at hc
  split_ifs at hc with hne; cases hc; exact hne.choose_spec

theorem findStronglyDiscriminantConstant_isSome_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (a b : FreeSemilatSup C) :
    (findStronglyDiscriminantConstant S a b).isSome ↔
      (stronglyDiscriminantConsts S a b).Nonempty := by
  rw [findStronglyDiscriminantConstant_def S]; split_ifs with hne <;> simp [hne]

/-- After `addDualAtomToDualConst S h` with `h` reaching `[b]` and not reaching `[c]`, any
`c ∈ GLc(a)` becomes strongly discriminant for `(a, b)`. -/
theorem stronglyDiscriminant_after_addDualAtom {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) {h : DualVertex C A B}
    {a b : FreeSemilatSup C} {c : C} (hc : c ∈ S.GLc (.term a))
    (hb : S.dReach h (.dual (.term b))) (hnoc : ¬ S.dReach h (.dual (.const c))) :
    c ∈ stronglyDiscriminantConsts (addDualAtomToDualConst S h) a b := by
  rw [mem_stronglyDiscriminantConsts]
  refine ⟨?_, none, none_mem_trace_addDualAtomToDualConst hS hb, fun hreach ↦ ?_⟩
  · rw [AlgebraGraphSystem.mem_GLc, AlgebraGraphSystem.mReach_def, addDualAtomToDualConst_def]
    simpa [AlgebraGraphSystem.mem_GLc, AlgebraGraphSystem.mReach_def] using hc
  · rw [AlgebraGraphSystem.mem_dualGU, ← liftMasterAtom_const (id : A → A) c,
      ← liftDualAtom_dual id some (.const c)] at hreach
    exact hnoc ((dReach_addDualAtom_none_iff S h (.dual (.const c))).mp hreach)

/-- Algorithm 1 (Appendix C, `main.tex:6967`): introduce a fresh master atom `none : Option A`
with edge `.atom none → .const c` and reversed dual edge
`.dual (.const c) → .dual (.atom none)`. -/
def addMasterAtomToConst {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) : AlgebraGraphSystem C (Option A) B where
  masterGraph := ⟨fun x y ↦ (∃ x₀ y₀, x = liftMasterAtom some x₀ ∧
    y = liftMasterAtom some y₀ ∧ S.masterGraph.Adj x₀ y₀) ∨ (x = .atom none ∧ y = .const c)⟩
  dualGraph := ⟨fun u v ↦ (∃ u₀ v₀, u = liftDualAtom some id u₀ ∧
    v = liftDualAtom some id v₀ ∧ S.dualGraph.Adj u₀ v₀) ∨
    (u = .dual (.const c) ∧ v = .dual (.atom none))⟩

lemma addMasterAtomToConst_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) : addMasterAtomToConst S c =
      ⟨⟨fun x y ↦ (∃ x₀ y₀, x = liftMasterAtom some x₀ ∧ y = liftMasterAtom some y₀ ∧
          S.masterGraph.Adj x₀ y₀) ∨ (x = .atom none ∧ y = .const c)⟩,
        ⟨fun u v ↦ (∃ u₀ v₀, u = liftDualAtom some id u₀ ∧ v = liftDualAtom some id v₀ ∧
          S.dualGraph.Adj u₀ v₀) ∨ (u = .dual (.const c) ∧ v = .dual (.atom none))⟩⟩ := by rfl

private lemma mReach_addMasterAtom_some_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) (x y : MasterVertex C A) :
    (addMasterAtomToConst S c).mReach (liftMasterAtom some x) (liftMasterAtom some y) ↔
      S.mReach x y := by
  rw [AlgebraGraphSystem.mReach_def, AlgebraGraphSystem.mReach_def]
  have hinj := liftMasterAtom_injective (C := C) (Option.some_injective A)
  refine reflTransGen_closed_iff (liftMasterAtom some) hinj
    (fun a b hab ↦ by rw [addMasterAtomToConst_def]; exact Or.inl ⟨a, b, rfl, rfl, hab⟩)
    fun a _ hab ↦ ?_
  rw [addMasterAtomToConst_def] at hab
  rcases hab with ⟨x₀, y₀, hx₀, rfl, hxy₀⟩ | ⟨hbad, _⟩
  · cases hinj hx₀; exact ⟨y₀, rfl, hxy₀⟩
  · cases a <;> cases hbad

private lemma mReach_addMasterAtom_none_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) (y : MasterVertex C A) :
    (addMasterAtomToConst S c).mReach (.atom none) (liftMasterAtom some y) ↔
      S.mReach (.const c) y := by
  rw [AlgebraGraphSystem.mReach_def]
  have hne : liftMasterAtom (C := C) some y ≠ .atom none := by cases y <;> simp
  rw [reflTransGen_source_iff (t := liftMasterAtom some (.const c)) ?_ ?_ hne]
  · rw [← AlgebraGraphSystem.mReach_def]; exact mReach_addMasterAtom_some_iff S c (.const c) y
  · rw [addMasterAtomToConst_def, liftMasterAtom_const]; exact Or.inr ⟨rfl, rfl⟩
  · intro z hz; rw [addMasterAtomToConst_def] at hz
    rcases hz with ⟨x₀, _, hx₀, _, _⟩ | ⟨_, rfl⟩
    · cases x₀ <;> cases hx₀
    · rw [liftMasterAtom_const]

private lemma dReach_addMasterAtom_some_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) (u v : DualVertex C A B) :
    (addMasterAtomToConst S c).dReach (liftDualAtom some id u) (liftDualAtom some id v) ↔
      S.dReach u v := by
  rw [AlgebraGraphSystem.dReach_def, AlgebraGraphSystem.dReach_def]
  have hinj := liftDualAtom_injective (C := C) (B := B) (B' := B)
    (Option.some_injective A) Function.injective_id
  refine reflTransGen_sink_ext_iff (liftDualAtom some id) hinj (.dual (.atom none))
    (fun a h ↦ by cases a with | dual x => cases x <;> cases h | atom _ => cases h)
    (fun a b hab ↦ by rw [addMasterAtomToConst_def]; exact Or.inl ⟨a, b, rfl, rfl, hab⟩)
    (fun a _ hab ↦ ?_) fun w hw ↦ ?_
  · rw [addMasterAtomToConst_def] at hab
    rcases hab with ⟨u₀, v₀, hu₀, rfl, huv₀⟩ | ⟨_, rfl⟩
    · cases hinj hu₀; exact Or.inr ⟨v₀, rfl, huv₀⟩
    · exact Or.inl rfl
  · rw [addMasterAtomToConst_def] at hw
    rcases hw with ⟨u₀, _, hu₀, _, _⟩ | ⟨hbad, _⟩
    · cases u₀ with | dual x₀ => cases x₀ <;> cases hu₀ | atom _ => cases hu₀
    · rw [MasterVertex.const_def] at hbad; cases hbad

private lemma dReach_addMasterAtom_none_iff {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) (ζ : B) :
    (addMasterAtomToConst S c).dReach (.atom ζ) (.dual (.atom none)) ↔
      S.dReach (.atom ζ) (.dual (.const c)) := by
  rw [AlgebraGraphSystem.dReach_def]
  have hne : (DualVertex.atom ζ : DualVertex C (Option A) B) ≠ .dual (.atom none) := by simp
  rw [reflTransGen_sink_iff (s := liftDualAtom some id (.dual (.const c))) ?_ ?_ hne]
  · rw [← AlgebraGraphSystem.dReach_def]
    exact dReach_addMasterAtom_some_iff S c (.atom ζ) (.dual (.const c))
  · rw [addMasterAtomToConst_def, liftDualAtom_dual, liftMasterAtom_const]
    exact Or.inr ⟨rfl, rfl⟩
  · intro z hz; rw [addMasterAtomToConst_def] at hz
    rcases hz with ⟨_, v₀, _, hv₀, _⟩ | ⟨rfl, _⟩
    · cases v₀ with | dual x₀ => cases x₀ <;> cases hv₀ | atom _ => cases hv₀
    · rw [liftDualAtom_dual, liftMasterAtom_const]

theorem addMasterAtomToConst_isValid {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (c : C)
    (hreach : ∀ t : FreeSemilatSup C,
      S.mReach (.const c) (.term t) → ∃ d ∈ t, S.mReach (.const c) (.const d)) :
    (addMasterAtomToConst S c).IsValid where
  const_to_term d t hd := by
    rw [← liftMasterAtom_const (C := C) some d, ← liftMasterAtom_term (C := C) some t]
    exact (mReach_addMasterAtom_some_iff S c (.const d) (.term t)).mpr (hS.const_to_term d t hd)
  atom_to_term_iff φ t := by
    cases φ with
    | none =>
      rw [← liftMasterAtom_term (C := C) (some : A → Option A) t, mReach_addMasterAtom_none_iff]
      simp only [← liftMasterAtom_const (C := C) (some : A → Option A),
        mReach_addMasterAtom_none_iff]
      refine ⟨hreach t, fun ⟨d, hd, hcd⟩ ↦ ?_⟩
      rw [AlgebraGraphSystem.mReach_def] at hcd ⊢
      exact hcd.trans (by rw [← AlgebraGraphSystem.mReach_def]; exact hS.const_to_term d t hd)
    | some a =>
      simp_rw [← liftMasterAtom_const (C := C) (some : A → Option A),
        ← liftMasterAtom_atom (C := C) (some : A → Option A) a,
        ← liftMasterAtom_term (C := C) (some : A → Option A) t, mReach_addMasterAtom_some_iff]
      exact hS.atom_to_term_iff a t
  reverse_edge x y hxy := by
    rw [addMasterAtomToConst_def] at hxy
    rcases hxy with ⟨x₀, y₀, rfl, rfl, hxy₀⟩ | ⟨rfl, rfl⟩
    · exact (dReach_addMasterAtom_some_iff S c (.dual y₀) (.dual x₀)).mpr
        (hS.reverse_edge x₀ y₀ hxy₀)
    · rw [AlgebraGraphSystem.dReach_def]
      exact .single (by rw [addMasterAtomToConst_def]; exact Or.inr ⟨rfl, rfl⟩)

private lemma mem_trace_addMasterAtomToConst {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) (x : MasterVertex C A) (ζ : B) :
    ζ ∈ (addMasterAtomToConst S c).trace (liftMasterAtom some x) ↔
      ζ ∈ S.trace x ∧ (S.mReach (.const c) x → ζ ∈ S.dualGLa (.dual (.const c))) := by
  simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
    AlgebraGraphSystem.mem_dualGLa]
  have hd : ∀ a : A, (addMasterAtomToConst S c).dReach (.atom ζ) (.dual (.atom (some a))) ↔
      S.dReach (.atom ζ) (.dual (.atom a)) := fun a ↦ by
    simpa using dReach_addMasterAtom_some_iff S c (.atom ζ) (.dual (.atom a))
  refine ⟨fun h ↦ ⟨fun φ hφ ↦ (hd φ).mp (h (some φ)
      ((mReach_addMasterAtom_some_iff S c (.atom φ) x).mpr hφ)),
    fun hcx ↦ (dReach_addMasterAtom_none_iff S c ζ).mp
      (h none ((mReach_addMasterAtom_none_iff S c x).mpr hcx))⟩, fun ⟨hx, hc⟩ φ hφ ↦ ?_⟩
  cases φ with
  | none =>
    exact (dReach_addMasterAtom_none_iff S c ζ).mpr
      (hc ((mReach_addMasterAtom_none_iff S c x).mp hφ))
  | some a =>
    exact (hd a).mpr (hx a ((mReach_addMasterAtom_some_iff S c (.atom a) x).mp hφ))

/-- Exact trace update formula for `addMasterAtomToConst`:
if `c` reaches `x` in `S`, `trace x` is intersected with `dualGLa (.dual (.const c))`. -/
theorem trace_addMasterAtomToConst_of_mReach {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {c : C} {x : MasterVertex C A} (hcx : S.mReach (.const c) x) :
    (addMasterAtomToConst S c).trace (liftMasterAtom some x) =
      S.trace x ∩ S.dualGLa (.dual (.const c)) := by
  ext ζ; rw [mem_trace_addMasterAtomToConst]; simp [hcx]

/-- When `c` does not reach `x` in `S`, `addMasterAtomToConst S c` leaves `trace x` unchanged. -/
theorem trace_addMasterAtomToConst_of_not_mReach {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {c : C} {x : MasterVertex C A}
    (hncx : ¬ S.mReach (.const c) x) :
    (addMasterAtomToConst S c).trace (liftMasterAtom some x) = S.trace x := by
  ext ζ; rw [mem_trace_addMasterAtomToConst]; simp [hncx]

/-- **Algorithm 1 Trace-Preservation Invariant (`negTrace_step_preserves`)**: Adding master atom
`φ → c` can only shrink traces, preserves `trace x` when `¬ mReach (.const c) x`, and preserves
any negative constraint `(r.1, r.2)` whose RHS `r.2` is not reached from `.const c`. -/
theorem negTrace_step_preserves {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) :
    (∀ x : MasterVertex C A,
      (addMasterAtomToConst S c).trace (liftMasterAtom some x) ⊆ S.trace x) ∧
    (∀ r : OrderRel C, ¬ S.mReach (.const c) (.term r.2) →
      ¬ (S.trace (.term r.2) ⊆ S.trace (.term r.1)) →
      ¬ ((addMasterAtomToConst S c).trace (.term r.2) ⊆
        (addMasterAtomToConst S c).trace (.term r.1))) := by
  have hsub : ∀ x : MasterVertex C A,
      (addMasterAtomToConst S c).trace (liftMasterAtom some x) ⊆ S.trace x := fun x ↦ by
    by_cases hcx : S.mReach (.const c) x
    · rw [trace_addMasterAtomToConst_of_mReach hcx]; exact Set.inter_subset_left
    · rw [trace_addMasterAtomToConst_of_not_mReach hcx]
  refine ⟨hsub, fun r hnr2 hr hsub' ↦ hr ?_⟩
  rw [← liftMasterAtom_term some r.2, trace_addMasterAtomToConst_of_not_mReach hnr2,
    ← liftMasterAtom_term some r.1] at hsub'
  exact hsub'.trans (hsub (.term r.1))

/-- **Algorithm 1 Resolution Lemma**: Choosing a strongly discriminant constant `c` for `(a, b)`
with `¬ S.mReach (.const c) (.term b)` enforces `¬ (Tr(b) ⊆ Tr(a))` in one step. -/
theorem negTrace_step_resolves {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {a b : FreeSemilatSup C} {c : C}
    (hc : c ∈ stronglyDiscriminantConsts S a b) (hncb : ¬ S.mReach (.const c) (.term b)) :
    ¬ ((addMasterAtomToConst S c).trace (.term b) ⊆
      (addMasterAtomToConst S c).trace (.term a)) := by
  rw [mem_stronglyDiscriminantConsts, AlgebraGraphSystem.mem_GLc] at hc
  simp only [AlgebraGraphSystem.mem_dualGU, AlgebraGraphSystem.dReach_def] at hc
  rcases hc with ⟨hca, ζ, hζb, hζc⟩; intro hsub
  have hζb' : ζ ∈ (addMasterAtomToConst S c).trace (.term b) := by
    rw [← liftMasterAtom_term some b, trace_addMasterAtomToConst_of_not_mReach hncb]; exact hζb
  have hζa' := hsub hζb'
  rw [← liftMasterAtom_term some a, trace_addMasterAtomToConst_of_mReach hca,
    Set.mem_inter_iff, AlgebraGraphSystem.mem_dualGLa, AlgebraGraphSystem.dReach_def] at hζa'
  exact hζc hζa'.2

/-- Algorithm 2 (Appendix C, `main.tex:6996`): add a dual edge `.atom ζ → .dual (.term d)`
when `Γ(ζ, e) = ∅`. -/
def addDualEdgeToDualTerm {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (ζ : B) (d : FreeSemilatSup C) :
    AlgebraGraphSystem C A B where
  masterGraph := S.masterGraph
  dualGraph := ⟨fun u v ↦ S.dualGraph.Adj u v ∨ (u = .atom ζ ∧ v = .dual (.term d))⟩

lemma addDualEdgeToDualTerm_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (ζ : B) (d : FreeSemilatSup C) :
    addDualEdgeToDualTerm S ζ d = ⟨S.masterGraph,
      ⟨fun u v ↦ S.dualGraph.Adj u v ∨ (u = .atom ζ ∧ v = .dual (.term d))⟩⟩ := by rfl

private lemma dReach_mono_addDualEdge {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {ζ : B} {d : FreeSemilatSup C} {u v : DualVertex C A B}
    (huv : S.dReach u v) : (addDualEdgeToDualTerm S ζ d).dReach u v := by
  rw [AlgebraGraphSystem.dReach_def] at huv ⊢
  exact reflTransGen_map id
    (fun _ _ hab ↦ by rw [addDualEdgeToDualTerm_def]; exact Or.inl hab) huv

theorem addDualEdgeToDualTerm_isValid {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) (ζ : B) (d : FreeSemilatSup C) :
    (addDualEdgeToDualTerm S ζ d).IsValid :=
  isValid_of_same_master hS (by rw [addDualEdgeToDualTerm_def]) fun x y hxy ↦
    dReach_mono_addDualEdge (hS.reverse_edge x y hxy)

private lemma dReach_addDualEdge_of_ne {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {ζ η : B}
    (hmin : ∀ η' : B, S.dReach (.atom η') (.atom ζ) → η' = ζ)
    (hne : η ≠ ζ) (d : FreeSemilatSup C) (u : DualVertex C A B) :
    (addDualEdgeToDualTerm S ζ d).dReach (.atom η) u ↔ S.dReach (.atom η) u := by
  refine ⟨fun hu ↦ ?_, dReach_mono_addDualEdge⟩
  rw [AlgebraGraphSystem.dReach_def] at hu ⊢
  induction hu with
  | refl => exact .refl
  | @tail _ _ _ hab ih =>
    rw [addDualEdgeToDualTerm_def] at hab
    rcases hab with hab | ⟨rfl, rfl⟩
    · exact .tail ih hab
    · exact False.elim (hne (hmin η (by rwa [AlgebraGraphSystem.dReach_def])))

/-- **Algorithm 2 Deficit-Shrinking Invariant (Branch 1, `addDualEdgeToDualTerm`)**: When dual
atom `ζ` has no incoming paths from other dual atoms, adding edge `ζ → [d]` removes `ζ` from the
deficit `Tr(e) \ Tr(d)` and leaves all other atoms unchanged. -/
theorem posTrace_step_shrinks_deficit_dualEdge {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} (hS : S.IsValid) {ζ : B}
    (hmin : ∀ η : B, S.dReach (.atom η) (.atom ζ) → η = ζ) (d e : FreeSemilatSup C) :
    (addDualEdgeToDualTerm S ζ d).trace (.term e) \
      (addDualEdgeToDualTerm S ζ d).trace (.term d) =
      (S.trace (.term e) \ S.trace (.term d)) \ {ζ} := by
  have hζd : ζ ∈ (addDualEdgeToDualTerm S ζ d).trace (.term d) := by
    apply (addDualEdgeToDualTerm S ζ d).dualGLa_subset_trace
      (addDualEdgeToDualTerm_isValid hS ζ d)
    rw [AlgebraGraphSystem.mem_dualGLa, AlgebraGraphSystem.dReach_def]
    exact .single (by rw [addDualEdgeToDualTerm_def]; exact Or.inr ⟨rfl, rfl⟩)
  have hother : ∀ (x : MasterVertex C A) (η : B), η ≠ ζ →
      (η ∈ (addDualEdgeToDualTerm S ζ d).trace x ↔ η ∈ S.trace x) := fun x η hne ↦ by
    simp only [AlgebraGraphSystem.mem_trace, AlgebraGraphSystem.mem_GLa,
      AlgebraGraphSystem.mem_dualGLa]
    have hGLa : ∀ φ : A, (addDualEdgeToDualTerm S ζ d).mReach (.atom φ) x ↔
        S.mReach (.atom φ) x := fun φ ↦ by
      rw [AlgebraGraphSystem.mReach_def, AlgebraGraphSystem.mReach_def, addDualEdgeToDualTerm_def]
    simp only [hGLa, dReach_addDualEdge_of_ne hmin hne]
  ext η; by_cases hη : η = ζ
  · subst hη; simp [hζd]
  · simp [hη, hother (.term e) η hη, hother (.term d) η hη]

/-- Algorithm 2 (Appendix C, `main.tex:6998-6999`): introduce a fresh master atom
`none : Option A` under an uncovered component constant `c ∈ Γ(ζ, e)`. -/
def addMasterAtomToDualUncovered {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) : AlgebraGraphSystem C (Option A) B :=
  addMasterAtomToConst S c

lemma addMasterAtomToDualUncovered_def {C : Type u} {A : Type v} {B : Type w}
    (S : AlgebraGraphSystem C A B) (c : C) :
    addMasterAtomToDualUncovered S c = addMasterAtomToConst S c := by rfl

/-- **Algorithm 2 Deficit-Shrinking Invariant (Branch 2, `addMasterAtomToDualUncovered`)**: If
`c ∈ GLc(e)` and `ζ ∉ dualGLa([c])`, adding master atom `φ → c` removes `ζ` from the deficit
`Tr(e) \ Tr(d)` without adding any new element to the deficit. -/
theorem posTrace_step_shrinks_deficit {C : Type u} {A : Type v} {B : Type w}
    {S : AlgebraGraphSystem C A B} {d e : FreeSemilatSup C} {c : C} {ζ : B}
    (hc : c ∈ S.GLc (.term e)) (hnc : ζ ∉ S.dualGLa (.dual (.const c))) :
    (addMasterAtomToDualUncovered S c).trace (.term e) \
      (addMasterAtomToDualUncovered S c).trace (.term d) ⊆
      (S.trace (.term e) \ S.trace (.term d)) \ {ζ} := by
  rw [AlgebraGraphSystem.mem_GLc] at hc; rw [addMasterAtomToDualUncovered_def]
  rintro η ⟨hηe, hηd⟩
  rw [← liftMasterAtom_term some e, trace_addMasterAtomToConst_of_mReach hc,
    Set.mem_inter_iff] at hηe
  refine ⟨⟨hηe.1, ?_⟩, fun h ↦ hnc (h ▸ hηe.2)⟩
  by_cases hcd : S.mReach (.const c) (.term d)
  · rw [← liftMasterAtom_term some d, trace_addMasterAtomToConst_of_mReach hcd,
      Set.mem_inter_iff] at hηd
    exact fun hmem ↦ hηd ⟨hmem, hηe.2⟩
  · rwa [← liftMasterAtom_term some d, trace_addMasterAtomToConst_of_not_mReach hcd] at hηd

private lemma masterVertex_const_eq_term {C : Type u} {A : Type v} {c : C}
    {t : FreeSemilatSup C} (h : (MasterVertex.const c : MasterVertex C A) = .term t) :
    c ∈ t := by
  rw [MasterVertex.const_def] at h; injection h with h'; rw [← h']
  exact FreeSemilatSup.mem_singleton.mpr rfl

private lemma masterVertex_const_inj {C : Type u} {A : Type v} {c₁ c₂ : C}
    (h : (MasterVertex.const c₁ : MasterVertex C A) = .const c₂) : c₁ = c₂ := by
  rw [MasterVertex.const_def] at h
  simpa [FreeSemilatSup.mem_singleton, eq_comm] using masterVertex_const_eq_term h.symm

private lemma masterVertex_term_eq_const_mem {C : Type u} {A : Type v} {c c' : C}
    {t : FreeSemilatSup C} (h : (MasterVertex.term t : MasterVertex C A) = .const c')
    (hc : c ∈ t) : c = c' := by
  rw [MasterVertex.const_def] at h; injection h with h'; rw [h'] at hc
  exact FreeSemilatSup.mem_singleton.mp hc

/-- Graph system induced by a dual atom assignment `dualAtoms : C → Set B`
(`main.tex:6902-6910`): master edges `c → t` for `c ∈ t`, reversed dual edges `[t] → [c]`,
and dual atom edges `ζ → [c]` for `ζ ∈ dualAtoms c`. -/
def dualModelGraphSystem {C : Type u} {B : Type w} (dualAtoms : C → Set B) :
    AlgebraGraphSystem C Empty B where
  masterGraph := ⟨fun x y ↦
    ∃ (c : C) (t : FreeSemilatSup C), c ∈ t ∧ x = .const c ∧ y = .term t⟩
  dualGraph := ⟨fun u v ↦ (∃ (c : C) (t : FreeSemilatSup C),
      c ∈ t ∧ u = .dual (.term t) ∧ v = .dual (.const c)) ∨
    (∃ (ζ : B) (c : C), ζ ∈ dualAtoms c ∧ u = .atom ζ ∧ v = .dual (.const c))⟩

lemma dualModelGraphSystem_def {C : Type u} {B : Type w} (dualAtoms : C → Set B) :
    dualModelGraphSystem dualAtoms =
      ⟨⟨fun x y ↦ ∃ (c : C) (t : FreeSemilatSup C), c ∈ t ∧ x = .const c ∧ y = .term t⟩,
        ⟨fun u v ↦ (∃ (c : C) (t : FreeSemilatSup C),
            c ∈ t ∧ u = .dual (.term t) ∧ v = .dual (.const c)) ∨
          (∃ (ζ : B) (c : C), ζ ∈ dualAtoms c ∧ u = .atom ζ ∧ v = .dual (.const c))⟩⟩ := by
  unfold dualModelGraphSystem; rfl

theorem dualModelGraphSystem_isValid {C : Type u} {B : Type w} (dualAtoms : C → Set B) :
    (dualModelGraphSystem dualAtoms).IsValid where
  const_to_term c t hc := by
    rw [AlgebraGraphSystem.mReach_def, dualModelGraphSystem_def]
    exact .single ⟨c, t, hc, rfl, rfl⟩
  atom_to_term_iff φ _ := φ.elim
  reverse_edge _ _ hxy := by
    rw [dualModelGraphSystem_def] at hxy; rcases hxy with ⟨c, t, hc, rfl, rfl⟩
    rw [AlgebraGraphSystem.dReach_def, dualModelGraphSystem_def]
    exact .single (Or.inl ⟨c, t, hc, rfl, rfl⟩)

private lemma dualModelGraphSystem_mReach_const {C : Type u} {B : Type w}
    (dualAtoms : C → Set B) {c : C} {t : FreeSemilatSup C}
    (h : (dualModelGraphSystem dualAtoms).mReach (.const c) (.term t)) : c ∈ t := by
  have hgen : ∀ w, (dualModelGraphSystem dualAtoms).mReach (.const c) w →
      w = .const c ∨ ∃ s, c ∈ s ∧ w = .term s := fun w hw ↦ by
    rw [AlgebraGraphSystem.mReach_def] at hw
    induction hw with
    | refl => exact Or.inl rfl
    | @tail b _ _ hab ih =>
      rw [dualModelGraphSystem_def] at hab; rcases hab with ⟨c', t', hc', hb, rfl⟩
      rcases ih with rfl | ⟨s, hcs, rfl⟩
      · cases masterVertex_const_inj hb.symm; exact Or.inr ⟨t', hc', rfl⟩
      · cases masterVertex_term_eq_const_mem hb hcs; exact Or.inr ⟨t', hc', rfl⟩
  rcases hgen (.term t) h with ht | ⟨s, hcs, hts⟩
  · exact masterVertex_const_eq_term ht.symm
  · cases hts; exact hcs

private lemma dualModelGraphSystem_dReach {C : Type u} {B : Type w}
    (dualAtoms : C → Set B) {u w : DualVertex C Empty B}
    (h : (dualModelGraphSystem dualAtoms).dReach u w) :
    u = w ∨ ∃ c : C, w = .dual (.const c) ∧
      ((∃ t, u = .dual (.term t) ∧ c ∈ t) ∨ (∃ ζ, u = .atom ζ ∧ ζ ∈ dualAtoms c)) := by
  rw [AlgebraGraphSystem.dReach_def] at h
  induction h with
  | refl => exact Or.inl rfl
  | @tail b _ _ hab ih =>
    rw [dualModelGraphSystem_def] at hab
    rcases hab with ⟨c, t, hc, hb, rfl⟩ | ⟨ζ, c, hζ, hb, rfl⟩
    · rcases ih with rfl | ⟨d, hd, hdu⟩
      · exact Or.inr ⟨c, rfl, Or.inl ⟨t, hb, hc⟩⟩
      · rw [hb] at hd; injection hd with hd'
        rw [masterVertex_term_eq_const_mem hd' hc]; exact Or.inr ⟨d, rfl, hdu⟩
    · rcases ih with rfl | ⟨d, hd, _⟩
      · exact Or.inr ⟨c, rfl, Or.inr ⟨ζ, hb, hζ⟩⟩
      · rw [hb] at hd; cases hd

@[simp, grind =]
theorem dualModelGraphSystem_dualGLa_const {C : Type u} {B : Type w}
    (dualAtoms : C → Set B) (c : C) :
    (dualModelGraphSystem dualAtoms).dualGLa (.dual (.const c)) = dualAtoms c := by
  ext ζ; rw [AlgebraGraphSystem.mem_dualGLa]
  refine ⟨fun h ↦ ?_, fun hζ ↦ ?_⟩
  · rcases dualModelGraphSystem_dReach dualAtoms h with
      hbad | ⟨d, hd, (⟨_, hbad, _⟩ | ⟨ζ', hζ', hmem⟩)⟩
    · cases hbad
    · cases hbad
    · injection hd with hd'; cases masterVertex_const_inj hd'.symm; cases hζ'; exact hmem
  · rw [AlgebraGraphSystem.dReach_def, dualModelGraphSystem_def]
    exact .single (Or.inr ⟨ζ, c, hζ, rfl, rfl⟩)

/-- Proof-faithful graph extension from Theorem 7 (Appendix B,
`main.tex:6902-6910`): adds one fresh master atom `Sum.inr c` per constant `c : C` with edges
`.atom (Sum.inr c) → .const c` and `.dual (.const c) → .dual (.atom (Sum.inr c))`, plus shared
dual edges `.atom ζ → .dual (.term t)` whenever `∀ c ∈ t, S₀.dReach (.atom ζ) (.dual (.const c))`.
-/
def extendWithMasterAndSharedDual {C : Type u} {A₀ : Type v} {B : Type w}
    (S₀ : AlgebraGraphSystem C A₀ B) : AlgebraGraphSystem C (A₀ ⊕ C) B where
  masterGraph := ⟨fun x y ↦ (∃ x₀ y₀, x = liftMasterAtom Sum.inl x₀ ∧
    y = liftMasterAtom Sum.inl y₀ ∧ S₀.masterGraph.Adj x₀ y₀) ∨
    (∃ c : C, x = .atom (Sum.inr c) ∧ y = .const c)⟩
  dualGraph := ⟨fun u v ↦ (∃ u₀ v₀, u = liftDualAtom Sum.inl id u₀ ∧
    v = liftDualAtom Sum.inl id v₀ ∧ S₀.dualGraph.Adj u₀ v₀) ∨
    (∃ c : C, u = .dual (.const c) ∧ v = .dual (.atom (Sum.inr c))) ∨
    (∃ (ζ : B) (t : FreeSemilatSup C),
      (∀ c ∈ t, S₀.dReach (.atom ζ) (.dual (.const c))) ∧ u = .atom ζ ∧ v = .dual (.term t))⟩

lemma extendWithMasterAndSharedDual_def {C : Type u} {A₀ : Type v} {B : Type w}
    (S₀ : AlgebraGraphSystem C A₀ B) : extendWithMasterAndSharedDual S₀ =
      ⟨⟨fun x y ↦ (∃ x₀ y₀, x = liftMasterAtom Sum.inl x₀ ∧ y = liftMasterAtom Sum.inl y₀ ∧
          S₀.masterGraph.Adj x₀ y₀) ∨ (∃ c : C, x = .atom (Sum.inr c) ∧ y = .const c)⟩,
        ⟨fun u v ↦ (∃ u₀ v₀, u = liftDualAtom Sum.inl id u₀ ∧ v = liftDualAtom Sum.inl id v₀ ∧
            S₀.dualGraph.Adj u₀ v₀) ∨
          (∃ c : C, u = .dual (.const c) ∧ v = .dual (.atom (Sum.inr c))) ∨
          (∃ (ζ : B) (t : FreeSemilatSup C),
            (∀ c ∈ t, S₀.dReach (.atom ζ) (.dual (.const c))) ∧
            u = .atom ζ ∧ v = .dual (.term t))⟩⟩ := by
  unfold extendWithMasterAndSharedDual; rfl

private lemma mReach_extend_inl_iff {C : Type u} {A₀ : Type v} {B : Type w}
    (S₀ : AlgebraGraphSystem C A₀ B) (x y : MasterVertex C A₀) :
    (extendWithMasterAndSharedDual S₀).mReach
        (liftMasterAtom Sum.inl x) (liftMasterAtom Sum.inl y) ↔ S₀.mReach x y := by
  rw [AlgebraGraphSystem.mReach_def, AlgebraGraphSystem.mReach_def]
  have hinj := liftMasterAtom_injective (C := C) (Sum.inl_injective (α := A₀) (β := C))
  refine reflTransGen_closed_iff (liftMasterAtom Sum.inl) hinj
    (fun a b hab ↦ by rw [extendWithMasterAndSharedDual_def]; exact Or.inl ⟨a, b, rfl, rfl, hab⟩)
    fun a _ hab ↦ ?_
  rw [extendWithMasterAndSharedDual_def] at hab
  rcases hab with ⟨x₀, y₀, hx₀, rfl, hxy₀⟩ | ⟨_, hbad, _⟩
  · cases hinj hx₀; exact ⟨y₀, rfl, hxy₀⟩
  · cases a <;> cases hbad

private lemma mReach_extend_inr_iff {C : Type u} {A₀ : Type v} {B : Type w}
    (S₀ : AlgebraGraphSystem C A₀ B) (c : C) (y : MasterVertex C A₀) :
    (extendWithMasterAndSharedDual S₀).mReach (.atom (Sum.inr c)) (liftMasterAtom Sum.inl y) ↔
      S₀.mReach (.const c) y := by
  rw [AlgebraGraphSystem.mReach_def]
  have hne : liftMasterAtom (C := C) Sum.inl y ≠ .atom (Sum.inr c) := by cases y <;> simp
  rw [reflTransGen_source_iff (t := liftMasterAtom Sum.inl (.const c)) ?_ ?_ hne]
  · rw [← AlgebraGraphSystem.mReach_def]; exact mReach_extend_inl_iff S₀ (.const c) y
  · rw [extendWithMasterAndSharedDual_def, liftMasterAtom_const]; exact Or.inr ⟨c, rfl, rfl⟩
  · intro z hz; rw [extendWithMasterAndSharedDual_def] at hz
    rcases hz with ⟨x₀, _, hx₀, _, _⟩ | ⟨_, h', rfl⟩
    · cases x₀ <;> cases hx₀
    · cases h'; rw [liftMasterAtom_const]

theorem extendWithMasterAndSharedDual_isValid {C : Type u} {A₀ : Type v} {B : Type w}
    {S₀ : AlgebraGraphSystem C A₀ B} (hS₀ : S₀.IsValid)
    (hconst : ∀ c (t : FreeSemilatSup C),
      S₀.mReach (.const c) (.term t) → ∃ d ∈ t, S₀.mReach (.const c) (.const d)) :
    (extendWithMasterAndSharedDual S₀).IsValid where
  const_to_term c t hc := by
    rw [← liftMasterAtom_const (C := C) (Sum.inl : A₀ → A₀ ⊕ C) c,
      ← liftMasterAtom_term (C := C) (Sum.inl : A₀ → A₀ ⊕ C) t]
    exact (mReach_extend_inl_iff S₀ (.const c) (.term t)).mpr (hS₀.const_to_term c t hc)
  atom_to_term_iff φ t := by
    cases φ with
    | inl a =>
      simp_rw [← liftMasterAtom_const (C := C) (Sum.inl : A₀ → A₀ ⊕ C),
        ← liftMasterAtom_atom (C := C) (Sum.inl : A₀ → A₀ ⊕ C) a,
        ← liftMasterAtom_term (C := C) (Sum.inl : A₀ → A₀ ⊕ C) t, mReach_extend_inl_iff]
      exact hS₀.atom_to_term_iff a t
    | inr c =>
      rw [← liftMasterAtom_term (C := C) (Sum.inl : A₀ → A₀ ⊕ C) t, mReach_extend_inr_iff]
      simp only [← liftMasterAtom_const (C := C) (Sum.inl : A₀ → A₀ ⊕ C), mReach_extend_inr_iff]
      refine ⟨hconst c t, fun ⟨d, hd, hcd⟩ ↦ ?_⟩
      rw [AlgebraGraphSystem.mReach_def] at hcd ⊢
      exact hcd.trans (by rw [← AlgebraGraphSystem.mReach_def]; exact hS₀.const_to_term d t hd)
  reverse_edge x y hxy := by
    rw [extendWithMasterAndSharedDual_def] at hxy
    rcases hxy with ⟨x₀, y₀, rfl, rfl, hxy₀⟩ | ⟨c, rfl, rfl⟩
    · have hrev := hS₀.reverse_edge x₀ y₀ hxy₀; rw [AlgebraGraphSystem.dReach_def] at hrev ⊢
      exact reflTransGen_map (liftDualAtom Sum.inl id) (fun a b hab ↦ by
        rw [extendWithMasterAndSharedDual_def]; exact Or.inl ⟨a, b, rfl, rfl, hab⟩) hrev
    · rw [AlgebraGraphSystem.dReach_def]
      exact .single (by
        rw [extendWithMasterAndSharedDual_def]; exact Or.inr (Or.inl ⟨c, rfl, rfl⟩))

private lemma dReach_extend_atom_inr_iff {C : Type u} {A₀ : Type v} {B : Type w}
    (S₀ : AlgebraGraphSystem C A₀ B) (ζ : B) (c : C) :
    (extendWithMasterAndSharedDual S₀).dReach (.atom ζ) (.dual (.atom (Sum.inr c))) ↔
      (extendWithMasterAndSharedDual S₀).dReach (.atom ζ) (.dual (.const c)) := by
  rw [AlgebraGraphSystem.dReach_def, AlgebraGraphSystem.dReach_def]
  have hne : (DualVertex.atom ζ : DualVertex C (A₀ ⊕ C) B) ≠ .dual (.atom (Sum.inr c)) := by simp
  refine reflTransGen_sink_iff (s := .dual (.const c)) ?_ ?_ hne
  · rw [extendWithMasterAndSharedDual_def]; exact Or.inr (Or.inl ⟨c, rfl, rfl⟩)
  · intro z hz; rw [extendWithMasterAndSharedDual_def] at hz
    rcases hz with ⟨_, v₀, _, hv₀, _⟩ | ⟨c', rfl, hc'⟩ | ⟨_, _, _, _, hbad⟩
    · cases v₀ with | dual x₀ => cases x₀ <;> cases hv₀ | atom _ => cases hv₀
    · injection hc' with hc''; cases hc''; rfl
    · cases hbad

private lemma dReach_eq_of_no_edge_to_atom {C : Type u} {A₀ : Type v} {B : Type w}
    {S₀ : AlgebraGraphSystem C A₀ B} (hsrc : ∀ u η, ¬ S₀.dualGraph.Adj u (.atom η))
    {u : DualVertex C A₀ B} {ζ : B} (h : S₀.dReach u (.atom ζ)) : u = .atom ζ := by
  rw [AlgebraGraphSystem.dReach_def] at h
  cases h with | refl => rfl | @tail b _ _ hbu => exact False.elim (hsrc b ζ hbu)

private lemma dReach_extend_atom_const {C : Type u} {A₀ : Type v} {B : Type w}
    {S₀ : AlgebraGraphSystem C A₀ B} (hsrc : ∀ u η, ¬ S₀.dualGraph.Adj u (.atom η))
    (hinter : ∀ (ζ : B) (t : FreeSemilatSup C) (c : C),
      (∀ d ∈ t, S₀.dReach (.atom ζ) (.dual (.const d))) →
      S₀.dReach (.dual (.term t)) (.dual (.const c)) → S₀.dReach (.atom ζ) (.dual (.const c)))
    {ζ : B} {c : C}
    (h : (extendWithMasterAndSharedDual S₀).dReach (.atom ζ) (.dual (.const c))) :
    S₀.dReach (.atom ζ) (.dual (.const c)) := by
  have hgen : ∀ w, (extendWithMasterAndSharedDual S₀).dReach (.atom ζ) w →
      (∃ d : C, w = .dual (.atom (Sum.inr d))) ∨
      ∃ w₀ : DualVertex C A₀ B, w = liftDualAtom Sum.inl id w₀ ∧
        (S₀.dReach (.atom ζ) w₀ ∨ ∃ t : FreeSemilatSup C,
          (∀ d ∈ t, S₀.dReach (.atom ζ) (.dual (.const d))) ∧
          S₀.dReach (.dual (.term t)) w₀) := fun w hw ↦ by
    rw [AlgebraGraphSystem.dReach_def] at hw
    induction hw with
    | refl => exact Or.inr ⟨.atom ζ, rfl, Or.inl (by rw [AlgebraGraphSystem.dReach_def])⟩
    | @tail b _ _ hab ih =>
      rw [extendWithMasterAndSharedDual_def] at hab
      rcases ih with ⟨d, rfl⟩ | ⟨b₀, rfl, hb₀⟩
      · rcases hab with ⟨u₀, _, hu₀, _, _⟩ | ⟨_, hbad, _⟩ | ⟨_, _, _, hbad, _⟩
        · cases u₀ with | dual x₀ => cases x₀ <;> cases hu₀ | atom _ => cases hu₀
        · rw [MasterVertex.const_def] at hbad; cases hbad
        · cases hbad
      · rcases hab with ⟨u₀, v₀, hu₀, rfl, huv₀⟩ | ⟨d', _, rfl⟩ | ⟨_, t, hζt, hb, rfl⟩
        · have hinj := liftDualAtom_injective (C := C) (B := B) (B' := B)
            (Sum.inl_injective (α := A₀) (β := C)) Function.injective_id
          cases hinj hu₀; refine Or.inr ⟨v₀, rfl, ?_⟩
          rcases hb₀ with hb₀ | ⟨t, hdt, htb⟩
          · exact Or.inl (by rw [AlgebraGraphSystem.dReach_def] at hb₀ ⊢; exact .tail hb₀ huv₀)
          · exact Or.inr ⟨t, hdt, by
              rw [AlgebraGraphSystem.dReach_def] at htb ⊢; exact .tail htb huv₀⟩
        · exact Or.inl ⟨d', rfl⟩
        · cases b₀ with
          | dual _ => cases hb
          | atom _ =>
            cases hb; rcases hb₀ with hb₀ | ⟨_, _, hbad⟩
            · cases dReach_eq_of_no_edge_to_atom hsrc hb₀
              exact Or.inr ⟨.dual (.term t), rfl,
                Or.inr ⟨t, hζt, by rw [AlgebraGraphSystem.dReach_def]⟩⟩
            · cases dReach_eq_of_no_edge_to_atom hsrc hbad
  rcases hgen _ h with ⟨d, hbad⟩ | ⟨w₀, hw₀, hw⟩
  · rw [MasterVertex.const_def] at hbad; cases hbad
  · rw [← liftMasterAtom_const (C := C) (Sum.inl : A₀ → A₀ ⊕ C) c,
      ← liftDualAtom_dual (Sum.inl : A₀ → A₀ ⊕ C) id (.const c)] at hw₀
    cases liftDualAtom_injective (C := C) (B := B) (B' := B)
      (Sum.inl_injective (α := A₀) (β := C)) Function.injective_id hw₀
    rcases hw with hw | ⟨t, hdt, htc⟩
    · exact hw
    · exact hinter ζ t c hdt htc

/-- Trace equality for `extendWithMasterAndSharedDual S₀` (`main.tex:6902-6910`):
every term `t` and constant `c` satisfies `trace x = dualGLa (.dual x)`, matching the
intersection `⋂ c ∈ t, S₀.dualGLa (.dual (.const c))`. -/
theorem extendWithMasterAndSharedDual_trace_eq_dualGLa {C : Type u} {A₀ : Type v} {B : Type w}
    {S₀ : AlgebraGraphSystem C A₀ B} (hS₀ : S₀.IsValid)
    (hconst : ∀ c (t : FreeSemilatSup C),
      S₀.mReach (.const c) (.term t) → ∃ d ∈ t, S₀.mReach (.const c) (.const d))
    (hsrc : ∀ u η, ¬ S₀.dualGraph.Adj u (.atom η))
    (hinter : ∀ (ζ : B) (t : FreeSemilatSup C) (c : C),
      (∀ d ∈ t, S₀.dReach (.atom ζ) (.dual (.const d))) →
      S₀.dReach (.dual (.term t)) (.dual (.const c)) → S₀.dReach (.atom ζ) (.dual (.const c))) :
    (∀ t : FreeSemilatSup C, (extendWithMasterAndSharedDual S₀).trace (.term t) =
      (extendWithMasterAndSharedDual S₀).dualGLa (.dual (.term t))) ∧
    (∀ c : C, (extendWithMasterAndSharedDual S₀).trace (.const c) =
      (extendWithMasterAndSharedDual S₀).dualGLa (.dual (.const c))) ∧
    (∀ t : FreeSemilatSup C, (extendWithMasterAndSharedDual S₀).dualGLa (.dual (.term t)) =
      ⋂ c ∈ t.toSet, S₀.dualGLa (.dual (.const c))) := by
  let S := extendWithMasterAndSharedDual S₀
  have hS : S.IsValid := extendWithMasterAndSharedDual_isValid hS₀ hconst
  have hmain : ∀ t : FreeSemilatSup C,
      S.trace (.term t) = ⋂ c ∈ t.toSet, S₀.dualGLa (.dual (.const c)) ∧
      S.dualGLa (.dual (.term t)) = ⋂ c ∈ t.toSet, S₀.dualGLa (.dual (.const c)) := fun t ↦ by
    have h₁ : S.dualGLa (.dual (.term t)) ⊆ S.trace (.term t) :=
      S.dualGLa_subset_trace hS (.term t)
    have h₂ : S.trace (.term t) ⊆ ⋂ c ∈ t.toSet, S₀.dualGLa (.dual (.const c)) := fun ζ hζ ↦ by
      simp only [Set.mem_iInter, FreeSemilatSup.mem_toSet, AlgebraGraphSystem.mem_dualGLa]
      intro c hc
      have hct : S.mReach (.atom (Sum.inr c)) (.term t) := by
        rw [← liftMasterAtom_term (C := C) (Sum.inl : A₀ → A₀ ⊕ C) t, mReach_extend_inr_iff]
        exact hS₀.const_to_term c t hc
      rw [AlgebraGraphSystem.mem_trace] at hζ
      have hζc := hζ (Sum.inr c) (AlgebraGraphSystem.mem_GLa.mpr hct)
      rw [AlgebraGraphSystem.mem_dualGLa, dReach_extend_atom_inr_iff] at hζc
      exact dReach_extend_atom_const hsrc hinter hζc
    have h₃ : (⋂ c ∈ t.toSet, S₀.dualGLa (.dual (.const c))) ⊆ S.dualGLa (.dual (.term t)) :=
      fun ζ hζ ↦ by
        simp only [Set.mem_iInter, FreeSemilatSup.mem_toSet, AlgebraGraphSystem.mem_dualGLa] at hζ
        rw [AlgebraGraphSystem.mem_dualGLa, AlgebraGraphSystem.dReach_def]
        exact .single (by
          simp only [S, extendWithMasterAndSharedDual_def]
          exact Or.inr (Or.inr ⟨ζ, t, hζ, rfl, rfl⟩))
    exact ⟨Set.Subset.antisymm h₂ (h₃.trans h₁), Set.Subset.antisymm (h₁.trans h₂) h₃⟩
  refine ⟨fun t ↦ (hmain t).1.trans (hmain t).2.symm, fun c ↦ ?_, fun t ↦ (hmain t).2⟩
  rw [MasterVertex.const_def]; exact (hmain _).1.trans (hmain _).2.symm

/-- **Theorem 7** (Appendix B, `main.tex:6895-6910`, `label: traceConsistence`, graph extension
form): Starting from any valid `S₀` representing dual relations of `R`,
`extendWithMasterAndSharedDual` yields a valid graph system with `trace = dualGLa ∘ dual`
satisfying `HasTraceConstraints R`. -/
theorem traceConsistence_of_dual_graph {C : Type u} {A₀ : Type v} {B : Type w}
    {R : RelSet C} {S₀ : AlgebraGraphSystem C A₀ B} (hS₀ : S₀.IsValid)
    (hconst : ∀ c (t : FreeSemilatSup C),
      S₀.mReach (.const c) (.term t) → ∃ d ∈ t, S₀.mReach (.const c) (.const d))
    (hsrc : ∀ u η, ¬ S₀.dualGraph.Adj u (.atom η))
    (hinter : ∀ (ζ : B) (t : FreeSemilatSup C) (c : C),
      (∀ d ∈ t, S₀.dReach (.atom ζ) (.dual (.const d))) →
      S₀.dReach (.dual (.term t)) (.dual (.const c)) → S₀.dReach (.atom ζ) (.dual (.const c)))
    (hpos : ∀ r ∈ R.pos,
      (⋂ c ∈ r.2.toSet, S₀.dualGLa (.dual (.const c))) ⊆
        (⋂ c ∈ r.1.toSet, S₀.dualGLa (.dual (.const c))))
    (hneg : ∀ r ∈ R.neg,
      ¬ ((⋂ c ∈ r.2.toSet, S₀.dualGLa (.dual (.const c))) ⊆
        (⋂ c ∈ r.1.toSet, S₀.dualGLa (.dual (.const c))))) :
    let S := extendWithMasterAndSharedDual S₀
    S.IsValid ∧
    (∀ t : FreeSemilatSup C, S.trace (.term t) = S.dualGLa (.dual (.term t))) ∧
    (∀ c : C, S.trace (.const c) = S.dualGLa (.dual (.const c))) ∧
    S.HasTraceConstraints R := by
  intro S
  obtain ⟨ht, hc, hdual⟩ := extendWithMasterAndSharedDual_trace_eq_dualGLa hS₀ hconst hsrc hinter
  refine ⟨extendWithMasterAndSharedDual_isValid hS₀ hconst, ht, hc, ?_⟩
  rw [AlgebraGraphSystem.hasTraceConstraints_def,
    AlgebraGraphSystem.hasPosTraceConstraints_def, AlgebraGraphSystem.hasNegTraceConstraints_def]
  exact ⟨fun r hr ↦ by rw [ht, ht, hdual, hdual]; exact hpos r hr,
    fun r hr ↦ by rw [ht, ht, hdual, hdual]; exact hneg r hr⟩

/-- **Theorem 7** (Appendix B, `main.tex:6895-6910`, `label: traceConsistence`, dual-model
extension): Given any dual atom assignment `dualAtoms : C → Set B` satisfying `[r.2] ≤ [r.1]` for
`r ∈ R.pos` and `¬ ([r.2] ≤ [r.1])` for `r ∈ R.neg`, `extendWithMasterAndSharedDual
(dualModelGraphSystem dualAtoms)` is valid, satisfies `trace = dualGLa ∘ dual`, and enforces
`HasTraceConstraints R`. -/
theorem traceConsistence_of_dual_model {C : Type u} {B : Type w} {R : RelSet C}
    (dualAtoms : C → Set B)
    (hpos : ∀ r ∈ R.pos, (⋂ c ∈ r.2.toSet, dualAtoms c) ⊆ (⋂ c ∈ r.1.toSet, dualAtoms c))
    (hneg : ∀ r ∈ R.neg, ¬ ((⋂ c ∈ r.2.toSet, dualAtoms c) ⊆ (⋂ c ∈ r.1.toSet, dualAtoms c))) :
    let S := extendWithMasterAndSharedDual (dualModelGraphSystem dualAtoms)
    S.IsValid ∧
    (∀ t : FreeSemilatSup C, S.trace (.term t) = S.dualGLa (.dual (.term t))) ∧
    (∀ c : C, S.trace (.const c) = S.dualGLa (.dual (.const c))) ∧
    S.HasTraceConstraints R := by
  refine traceConsistence_of_dual_graph (dualModelGraphSystem_isValid dualAtoms)
    (fun c t ht ↦ ⟨c, dualModelGraphSystem_mReach_const dualAtoms ht,
      by rw [AlgebraGraphSystem.mReach_def]⟩)
    (fun u η hu ↦ by
      rw [dualModelGraphSystem_def] at hu
      rcases hu with ⟨_, _, _, _, hbad⟩ | ⟨_, _, _, _, hbad⟩ <;> cases hbad)
    (fun ζ t c hζ htc ↦ ?_) ?_ ?_
  · rcases dualModelGraphSystem_dReach dualAtoms htc with hbad | ⟨d, hd, hdu⟩
    · injection hbad with hbad'; exact hζ c (masterVertex_const_eq_term hbad'.symm)
    · injection hd with hd'; cases masterVertex_const_inj hd'.symm
      rcases hdu with ⟨t', ht', hc'⟩ | ⟨_, hbad, _⟩
      · injection ht' with ht''; cases ht''; exact hζ c hc'
      · cases hbad
  · simpa [dualModelGraphSystem_dualGLa_const] using hpos
  · simpa [dualModelGraphSystem_dualGLa_const] using hneg

/-- **Theorem 7** (Appendix B, `main.tex:6895-6910`, `label: traceConsistence`, existence): For any
consistent relation set `R`, there exists a valid `AlgebraGraphSystem` enforcing all positive and
negative trace constraints of `R`. -/
theorem traceConsistence_of_consistent {C : Type u} {R : RelSet C} (hR : R.Consistent) :
    ∃ (A B : Type u) (S : AlgebraGraphSystem C A B), S.IsValid ∧ S.HasTraceConstraints R := by
  obtain ⟨B, M, hM⟩ := (RelSet.consistent_iff_exists_atomizedModel R).mp hR
  let dualAtoms : C → Set B := fun c ↦ {ξ : B | ξ ∉ M.constAtoms c}
  have hle_iff : ∀ u v : FreeSemilatSup C,
      (invertedAtomizedModel dualAtoms).modelLe u v ↔ M.modelLe u v := fun u v ↦ by
    simp only [AtomizedModel.modelLe_iff, AtomizedModel.mem_termAtoms, Set.subset_def,
      invertedAtomizedModel_constAtoms, Set.mem_ofPred_eq, dualAtoms, not_not]
  rw [AtomizedModel.models_iff] at hM
  have hpos : ∀ r ∈ R.pos,
      (⋂ c ∈ r.2.toSet, dualAtoms c) ⊆ (⋂ c ∈ r.1.toSet, dualAtoms c) := fun r hr ↦
    (termInversion_modelLe_iff dualAtoms r.1 r.2).mpr ((hle_iff r.1 r.2).mpr (hM.1 r hr))
  have hneg : ∀ r ∈ R.neg,
      ¬ ((⋂ c ∈ r.2.toSet, dualAtoms c) ⊆ (⋂ c ∈ r.1.toSet, dualAtoms c)) := fun r hr hsub ↦
    hM.2 r hr ((hle_iff r.1 r.2).mp ((termInversion_modelLe_iff dualAtoms r.1 r.2).mp hsub))
  obtain ⟨hval, _, _, htc⟩ := traceConsistence_of_dual_model dualAtoms hpos hneg
  exact ⟨Empty ⊕ C, B, extendWithMasterAndSharedDual (dualModelGraphSystem dualAtoms), hval, htc⟩

end Papers.arxiv_1803_05252
