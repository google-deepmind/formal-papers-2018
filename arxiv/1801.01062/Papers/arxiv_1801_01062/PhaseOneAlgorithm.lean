module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Legerský, Milena Svobodová,
   "Construction of Algorithms for Parallel Addition", arXiv:1801.01062 (v2),
   https://arxiv.org/abs/1801.01062, DOI: https://doi.org/10.1016/j.tcs.2019.08.010. Original
   paper copyright (c) 2018 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1801_01062.CompanionNorm
public import Papers.arxiv_1801_01062.PhaseTwoAlgorithm

/-!
# Phase 1 of the Extending Window Method: Candidate Sets and Norm-Guided Extensions

Formalization of Phase 1 of the Extending Window Method (EWM) for constructing finite
weight-coefficient sets in complex numeration systems $(\beta, \mathcal{A})$ over subrings
$R \subseteq \mathbb{C}$ (including both $\mathbb{Z}[\beta]$ and $\mathbb{Z}[\omega]$), together
with the $\beta$-norm tie-breaking variant of the Phase 2 minimal-set selection operator, from
Jan Legerský and Milena Svobodová, *Construction of Algorithms for Parallel Addition*
(`arXiv:1801.01062v2`, Sections 4.1, 4.2, and 6). All results are proved under standard Lean
axioms.

## Main declarations

- **Phase 1 candidate sets**:
  `phaseOneCandSet`, `phaseOneCandSet_def`, `mem_phaseOneCandSet_iff`,
  `mem_phaseOneCandSet_iff_div`, `phaseOneCandSet_finite`, `phaseOneCandSet_nonempty`,
  `subset_add_smul_iff_phaseOneCandSet_inter_nonempty`.
- **Iterative Phase 1 sequences and stabilization soundness**:
  `IsPhaseOneSeq`, `isPhaseOneSeq_def`, `isPhaseOneSeq_iff`, `IsPhaseOneSeq.zero_eq`,
  `IsPhaseOneSeq.finite`, `IsPhaseOneSeq.subset_succ`, `IsPhaseOneSeq.subset_of_le`,
  `IsPhaseOneSeq.zero_mem`, `IsPhaseOneSeq.subset_subring`,
  `IsPhaseOneSeq.add_subset_add_smul_succ`, `PhaseOneConvergesAt`, `PhaseOneConverges`,
  `IsPhaseOneSeq.sound_of_convergesAt`, `IsPhaseOneSeq.isWeightCoeffSet_of_convergesAt`.
- **Concrete norm-guided Phase 1 extension and Phase 2 $\beta$-norm selection**:
  `forcedStep`, `extendWeightCoeffSet`, `algorithmTwoSeq`, `isPhaseOneSeq_algorithmTwoSeq`,
  `algorithmTwoAbsSeq`, `isPhaseOneSeq_algorithmTwoAbsSeq`, `betaNormTotal`, `betaNormTotal_coe`,
  `algorithmTwoBetaNormSeq`, `isPhaseOneSeq_algorithmTwoBetaNormSeq`, `minimalSetBetaNorm`,
  `minimalSetBetaNorm_subset`, `minimalSetBetaNorm_covers`,
  `isPhaseTwoFamily_minimalSetBetaNorm`,
  `isPhaseTwoFamily_minimalSetBetaNorm_of_isWeightCoeffSet`,
  `ewm_converges_not_isWeightFunction`.

## Source correspondence

From `ConstructionOfAlgorithmsForParallelAddition.tex` (`arXiv:1801.01062v2`):
- **Section 4.1 (Algorithms 1–2)**: `phaseOneCandSet`,
  `mem_phaseOneCandSet_iff_div`, `phaseOneCandSet_finite`, `phaseOneCandSet_nonempty`,
  `subset_add_smul_iff_phaseOneCandSet_inter_nonempty`, `IsPhaseOneSeq`, `PhaseOneConvergesAt`,
  `PhaseOneConverges`, `IsPhaseOneSeq.sound_of_convergesAt`,
  `IsPhaseOneSeq.isWeightCoeffSet_of_convergesAt`, `forcedStep`, `extendWeightCoeffSet`,
  `algorithmTwoSeq`, `isPhaseOneSeq_algorithmTwoSeq`, `algorithmTwoAbsSeq`,
  `isPhaseOneSeq_algorithmTwoAbsSeq`, `betaNormTotal`, `algorithmTwoBetaNormSeq`,
  `isPhaseOneSeq_algorithmTwoBetaNormSeq`.
- **Section 4.2 (Algorithms 3–4) & Section 6**:
  `minimalSetBetaNorm`, `minimalSetBetaNorm_subset`, `minimalSetBetaNorm_covers`,
  `isPhaseTwoFamily_minimalSetBetaNorm`,
  `isPhaseTwoFamily_minimalSetBetaNorm_of_isWeightCoeffSet`,
  `ewm_converges_not_isWeightFunction`.

## Formalization Notes

In `arXiv:1801.01062v2`, Phase 1 (Algorithms 1–2) and Phase 2 (Algorithms 3–4) together state
(Algorithm 3 output specification) that the extracted map $q$ is a weight function
(Definition 4.2, requiring $q(0,\ldots,0) = 0$) whenever Phase 1 stabilizes and every Phase 2
window set reaches cardinality $1$, without enforcing $0 \in \mathcal{Q}_{[0,\ldots,0]}$. On the
expanding system $\beta = -3$, $\mathcal{A} = \{0,1,3,4,5,6,7\}$ with
$\mathcal{A}[\beta] = \mathbb{Z}[\beta]$ and $\mathcal{B} = \mathcal{A} + \mathcal{A}$, Phase 1
stabilizes at $\mathcal{Q}_0 = \{-3,-2,-1,0,1,2\}$ for every `normFn` (including both modulus and
$\beta$-norm) and Phase 2 stabilizes at $r = 2$ with $\mathcal{Q}_{[0,0]} = \{1\}$ for every
`score` (including both center-of-gravity and $\beta$-norm), so the extracted map fails
$q(0,0) = 0$ and its local conversion fails finite support on $0$
(`ewm_converges_not_isWeightFunction`). See `README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_1801_01062

open scoped Pointwise

section PhaseOneCandSet

/-- The Phase 1 candidate set `C_x` of weight coefficients `q ∈ R` covering `x` modulo `β` with a
digit in `A`, i.e., satisfying `∃ a ∈ A, x = a + β * q`. -/
def phaseOneCandSet (β : ℂ) (R : Subring ℂ) (A : Set ℂ) (x : ℂ) : Set ℂ :=
  {q | q ∈ R ∧ ∃ a ∈ A, x = a + β * q}

/-- Definitional unfolding of `phaseOneCandSet`. -/
lemma phaseOneCandSet_def (β : ℂ) (R : Subring ℂ) (A : Set ℂ) (x : ℂ) :
    phaseOneCandSet β R A x = {q | q ∈ R ∧ ∃ a ∈ A, x = a + β * q} := rfl

/-- Membership characterization for `phaseOneCandSet`. -/
@[simp, grind =] theorem mem_phaseOneCandSet_iff {β : ℂ} {R : Subring ℂ} {A : Set ℂ} {x q : ℂ} :
    q ∈ phaseOneCandSet β R A x ↔ q ∈ R ∧ ∃ a ∈ A, x = a + β * q := Iff.rfl

/-- Quotient characterization of `phaseOneCandSet` when `β ≠ 0`: `q ∈ phaseOneCandSet β R A x` if
and only if `q ∈ R` and there exists `a ∈ A` with `x - a = β * q` and `q = (x - a) / β`. -/
theorem mem_phaseOneCandSet_iff_div {β : ℂ} (hβ : β ≠ 0) {R : Subring ℂ} {A : Set ℂ} {x q : ℂ} :
    q ∈ phaseOneCandSet β R A x ↔ q ∈ R ∧ ∃ a ∈ A, x - a = β * q ∧ q = (x - a) / β := by
  rw [mem_phaseOneCandSet_iff]
  refine ⟨fun ⟨hqR, a, ha, hx⟩ ↦ ⟨hqR, a, ha, by linear_combination hx, ?_⟩,
    fun ⟨hqR, a, ha, hsub, _⟩ ↦ ⟨hqR, a, ha, by linear_combination hsub⟩⟩
  have hsub : x - a = β * q := by linear_combination hx
  rw [hsub, mul_div_cancel_left₀ q hβ]

/-- For `β ≠ 0` and finite `A`, the candidate set `phaseOneCandSet β R A x` is finite. -/
theorem phaseOneCandSet_finite {β : ℂ} (hβ : β ≠ 0) {R : Subring ℂ} {A : Set ℂ} (hA : A.Finite)
    (x : ℂ) : (phaseOneCandSet β R A x).Finite := by
  refine (hA.image fun a ↦ (x - a) / β).subset fun q hq ↦ ?_
  obtain ⟨_, a, ha, _, rfl⟩ := (mem_phaseOneCandSet_iff_div hβ).mp hq
  exact ⟨a, ha, rfl⟩

/-- When `A` covers all congruence classes modulo `β` in `R`, `phaseOneCandSet β R A x` is
nonempty for every `x ∈ R`. -/
theorem phaseOneCandSet_nonempty {β : ℂ} {R : Subring ℂ} {A : Set ℂ} (hcov : CoversMod β R A)
    {x : ℂ} (hx : x ∈ R) : (phaseOneCandSet β R A x).Nonempty := by
  obtain ⟨a, ha, q, hqR, hx_eq⟩ := hcov x hx
  exact ⟨q, hqR, a, ha, hx_eq⟩

/-- For any subset `Q' ⊆ R`, covering `S ⊆ A + β • Q'` is equivalent to every `x ∈ S` having
nonempty intersection `phaseOneCandSet β R A x ∩ Q'`. -/
theorem subset_add_smul_iff_phaseOneCandSet_inter_nonempty {β : ℂ} {R : Subring ℂ}
    {A S Q' : Set ℂ} (hQ' : Q' ⊆ (R : Set ℂ)) :
    S ⊆ A + (β • Q') ↔ ∀ x ∈ S, (phaseOneCandSet β R A x ∩ Q').Nonempty := by
  constructor
  · intro hsub x hx
    obtain ⟨a, ha, _, ⟨q, hq, rfl⟩, hxq⟩ := hsub hx
    exact ⟨q, ⟨hQ' hq, a, ha, by simpa [smul_eq_mul] using hxq.symm⟩, hq⟩
  · intro hinter x hx
    obtain ⟨q, ⟨_, a, ha, rfl⟩, hq⟩ := hinter x hx
    exact Set.add_mem_add ha ⟨q, hq, rfl⟩

end PhaseOneCandSet

section PhaseOneSequence

/-- Predicate characterizing an iterative Phase 1 sequence `Qseq : ℕ → Set ℂ` over a subring `R`:
starting at `Qseq 0 = {0}`, each `Qseq k` is finite and extends monotonically inside
`Qseq k ∪ ⋃ x ∈ B + Qseq k, phaseOneCandSet β R A x` so that every `x ∈ B + Qseq k` has at least
one candidate in `Qseq (k + 1)`. -/
def IsPhaseOneSeq (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) (Qseq : ℕ → Set ℂ) : Prop :=
  Qseq 0 = {0} ∧
  (∀ k, (Qseq k).Finite) ∧
  (∀ k, Qseq k ⊆ Qseq (k + 1)) ∧
  (∀ k, Qseq (k + 1) ⊆ Qseq k ∪ ⋃ x ∈ B + Qseq k, phaseOneCandSet β R A x) ∧
  (∀ k, ∀ x ∈ B + Qseq k, (phaseOneCandSet β R A x ∩ Qseq (k + 1)).Nonempty)

/-- Definitional unfolding of `IsPhaseOneSeq`. -/
lemma isPhaseOneSeq_def (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) (Qseq : ℕ → Set ℂ) :
    IsPhaseOneSeq β R A B Qseq =
      (Qseq 0 = {0} ∧
      (∀ k, (Qseq k).Finite) ∧
      (∀ k, Qseq k ⊆ Qseq (k + 1)) ∧
      (∀ k, Qseq (k + 1) ⊆ Qseq k ∪ ⋃ x ∈ B + Qseq k, phaseOneCandSet β R A x) ∧
      (∀ k, ∀ x ∈ B + Qseq k, (phaseOneCandSet β R A x ∩ Qseq (k + 1)).Nonempty)) := rfl

/-- Characterization of `IsPhaseOneSeq`. -/
@[simp, grind =] theorem isPhaseOneSeq_iff {β : ℂ} {R : Subring ℂ} {A B : Set ℂ}
    {Qseq : ℕ → Set ℂ} :
    IsPhaseOneSeq β R A B Qseq ↔
      Qseq 0 = {0} ∧
      (∀ k, (Qseq k).Finite) ∧
      (∀ k, Qseq k ⊆ Qseq (k + 1)) ∧
      (∀ k, Qseq (k + 1) ⊆ Qseq k ∪ ⋃ x ∈ B + Qseq k, phaseOneCandSet β R A x) ∧
      (∀ k, ∀ x ∈ B + Qseq k, (phaseOneCandSet β R A x ∩ Qseq (k + 1)).Nonempty) := Iff.rfl

/-- Initial condition `Qseq 0 = {0}` of a Phase 1 sequence. -/
theorem IsPhaseOneSeq.zero_eq {β : ℂ} {R : Subring ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β R A B Qseq) : Qseq 0 = {0} := hQ.1

/-- Finiteness of each term `Qseq k` in a Phase 1 sequence. -/
theorem IsPhaseOneSeq.finite {β : ℂ} {R : Subring ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β R A B Qseq) (k : ℕ) : (Qseq k).Finite := hQ.2.1 k

/-- One-step monotonicity `Qseq k ⊆ Qseq (k + 1)` of a Phase 1 sequence. -/
theorem IsPhaseOneSeq.subset_succ {β : ℂ} {R : Subring ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β R A B Qseq) (k : ℕ) : Qseq k ⊆ Qseq (k + 1) := hQ.2.2.1 k

/-- Monotonicity `Qseq i ⊆ Qseq j` for `i ≤ j` of a Phase 1 sequence. -/
theorem IsPhaseOneSeq.subset_of_le {β : ℂ} {R : Subring ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β R A B Qseq) {i j : ℕ} (hij : i ≤ j) : Qseq i ⊆ Qseq j := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp hij; exact Set.Subset.rfl
  | succ j ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (hQ.subset_succ j)

/-- Zero belongs to every term `Qseq k` of a Phase 1 sequence. -/
theorem IsPhaseOneSeq.zero_mem {β : ℂ} {R : Subring ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β R A B Qseq) (k : ℕ) : (0 : ℂ) ∈ Qseq k :=
  hQ.subset_of_le (Nat.zero_le k) (by simp [hQ.zero_eq])

/-- Every term `Qseq k` of a Phase 1 sequence over `R` is contained in `R`. -/
theorem IsPhaseOneSeq.subset_subring {β : ℂ} {R : Subring ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β R A B Qseq) (k : ℕ) : Qseq k ⊆ (R : Set ℂ) := by
  induction k with
  | zero => rw [hQ.zero_eq, Set.singleton_subset_iff]; exact R.zero_mem
  | succ k ih =>
    intro q hq
    rcases hQ.2.2.2.1 k hq with hqk | hcand
    · exact ih hqk
    · obtain ⟨_, ⟨x, _, rfl⟩, _, ⟨_, rfl⟩, hqx⟩ := hcand
      exact hqx.1

/-- One-step covering inclusion `B + Qseq k ⊆ A + β • Qseq (k + 1)` of a Phase 1 sequence. -/
theorem IsPhaseOneSeq.add_subset_add_smul_succ {β : ℂ} {R : Subring ℂ} {A B : Set ℂ}
    {Qseq : ℕ → Set ℂ} (hQ : IsPhaseOneSeq β R A B Qseq) (k : ℕ) :
    B + Qseq k ⊆ A + (β • Qseq (k + 1)) :=
  (subset_add_smul_iff_phaseOneCandSet_inter_nonempty (hQ.subset_subring (k + 1))).mpr
    (hQ.2.2.2.2 k)

/-- Phase 1 converges at step `k` if `Qseq (k + 1) = Qseq k`. -/
def PhaseOneConvergesAt (Qseq : ℕ → Set ℂ) (k : ℕ) : Prop := Qseq (k + 1) = Qseq k

/-- Definitional unfolding of `PhaseOneConvergesAt`. -/
lemma phaseOneConvergesAt_def (Qseq : ℕ → Set ℂ) (k : ℕ) :
    PhaseOneConvergesAt Qseq k = (Qseq (k + 1) = Qseq k) := rfl

/-- Characterization of `PhaseOneConvergesAt`. -/
@[simp, grind =] theorem phaseOneConvergesAt_iff {Qseq : ℕ → Set ℂ} {k : ℕ} :
    PhaseOneConvergesAt Qseq k ↔ Qseq (k + 1) = Qseq k := Iff.rfl

/-- Phase 1 converges if `PhaseOneConvergesAt Qseq k` holds for some step `k : ℕ`. -/
def PhaseOneConverges (Qseq : ℕ → Set ℂ) : Prop := ∃ k : ℕ, PhaseOneConvergesAt Qseq k

/-- Definitional unfolding of `PhaseOneConverges`. -/
lemma phaseOneConverges_def (Qseq : ℕ → Set ℂ) :
    PhaseOneConverges Qseq = ∃ k : ℕ, PhaseOneConvergesAt Qseq k := rfl

/-- Characterization of `PhaseOneConverges`. -/
@[simp, grind =] theorem phaseOneConverges_iff {Qseq : ℕ → Set ℂ} :
    PhaseOneConverges Qseq ↔ ∃ k : ℕ, PhaseOneConvergesAt Qseq k := Iff.rfl

/-- Soundness of Phase 1 over an arbitrary subring `R`: when `Qseq` stabilizes at `k`, `Qseq k`
is a finite subset of `R` containing `0` with `B + Qseq k ⊆ A + β • Qseq k`. -/
theorem IsPhaseOneSeq.sound_of_convergesAt {β : ℂ} {R : Subring ℂ} {A B : Set ℂ}
    {Qseq : ℕ → Set ℂ} (hQ : IsPhaseOneSeq β R A B Qseq) {k : ℕ}
    (hconv : PhaseOneConvergesAt Qseq k) :
    (Qseq k).Finite ∧ (0 : ℂ) ∈ Qseq k ∧ Qseq k ⊆ (R : Set ℂ) ∧
      B + Qseq k ⊆ A + (β • Qseq k) :=
  ⟨hQ.finite k, hQ.zero_mem k, hQ.subset_subring k, hconv ▸ hQ.add_subset_add_smul_succ k⟩

/-- Soundness of Phase 1 over `ℤ[β]`: if `IsPhaseOneSeq` over `(Algebra.adjoin ℤ {β}).toSubring`
stabilizes at `k`, then `Qseq k` is a valid weight-coefficient set `IsWeightCoeffSet β A B`. -/
theorem IsPhaseOneSeq.isWeightCoeffSet_of_convergesAt {β : ℂ} {A B : Set ℂ} {Qseq : ℕ → Set ℂ}
    (hQ : IsPhaseOneSeq β (Algebra.adjoin ℤ ({β} : Set ℂ)).toSubring A B Qseq) {k : ℕ}
    (hconv : PhaseOneConvergesAt Qseq k) : IsWeightCoeffSet β A B (Qseq k) := by
  obtain ⟨hfin, h0, hsub, hcov⟩ := hQ.sound_of_convergesAt hconv
  exact ⟨hfin, h0, fun q hq ↦ hsub hq, hcov⟩

end PhaseOneSequence

section NormGuidedExtensions

/-- First substep of the Phase 1 extension rule: adjoin to `Qk` every forced candidate `q` for
which `phaseOneCandSet β R A x = {q}` at some `x ∈ B + Qk`. -/
def forcedStep (β : ℂ) (R : Subring ℂ) (A B Qk : Set ℂ) : Set ℂ :=
  Qk ∪ {q | ∃ x ∈ B + Qk, phaseOneCandSet β R A x = {q}}

/-- Definitional unfolding of `forcedStep`. -/
lemma forcedStep_def (β : ℂ) (R : Subring ℂ) (A B Qk : Set ℂ) :
    forcedStep β R A B Qk = Qk ∪ {q | ∃ x ∈ B + Qk, phaseOneCandSet β R A x = {q}} := rfl

/-- Membership characterization for `forcedStep`. -/
@[simp, grind =] theorem mem_forcedStep_iff {β : ℂ} {R : Subring ℂ} {A B Qk : Set ℂ} {q : ℂ} :
    q ∈ forcedStep β R A B Qk ↔
      q ∈ Qk ∨ ∃ x ∈ B + Qk, phaseOneCandSet β R A x = {q} := Iff.rfl

/-- `Qk` is contained in `forcedStep β R A B Qk`. -/
theorem subset_forcedStep (β : ℂ) (R : Subring ℂ) (A B Qk : Set ℂ) :
    Qk ⊆ forcedStep β R A B Qk := Set.subset_union_left

/-- Concrete Phase 1 set-extension operator parameterized by `normFn : ℂ → ℝ`: first form
`forcedStep β R A B Qk`, then for every `x ∈ B + Qk` whose candidate set is disjoint from
`forcedStep β R A B Qk`, adjoin all `normFn`-minimal elements of `phaseOneCandSet β R A x`. -/
def extendWeightCoeffSet (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) (normFn : ℂ → ℝ)
    (Qk : Set ℂ) : Set ℂ :=
  forcedStep β R A B Qk ∪
    {q | ∃ x ∈ B + Qk, Disjoint (phaseOneCandSet β R A x) (forcedStep β R A B Qk) ∧
      q ∈ phaseOneCandSet β R A x ∧ ∀ q' ∈ phaseOneCandSet β R A x, normFn q ≤ normFn q'}

/-- Definitional unfolding of `extendWeightCoeffSet`. -/
lemma extendWeightCoeffSet_def (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) (normFn : ℂ → ℝ)
    (Qk : Set ℂ) :
    extendWeightCoeffSet β R A B normFn Qk =
      forcedStep β R A B Qk ∪
        {q | ∃ x ∈ B + Qk, Disjoint (phaseOneCandSet β R A x) (forcedStep β R A B Qk) ∧
          q ∈ phaseOneCandSet β R A x ∧
            ∀ q' ∈ phaseOneCandSet β R A x, normFn q ≤ normFn q'} := rfl

/-- Membership characterization for `extendWeightCoeffSet`. -/
@[simp, grind =] theorem mem_extendWeightCoeffSet_iff {β : ℂ} {R : Subring ℂ} {A B : Set ℂ}
    {normFn : ℂ → ℝ} {Qk : Set ℂ} {q : ℂ} :
    q ∈ extendWeightCoeffSet β R A B normFn Qk ↔
      q ∈ forcedStep β R A B Qk ∨
        ∃ x ∈ B + Qk, Disjoint (phaseOneCandSet β R A x) (forcedStep β R A B Qk) ∧
          q ∈ phaseOneCandSet β R A x ∧
            ∀ q' ∈ phaseOneCandSet β R A x, normFn q ≤ normFn q' := Iff.rfl

/-- `forcedStep β R A B Qk` is contained in `extendWeightCoeffSet β R A B normFn Qk`. -/
theorem forcedStep_subset_extendWeightCoeffSet (β : ℂ) (R : Subring ℂ) (A B : Set ℂ)
    (normFn : ℂ → ℝ) (Qk : Set ℂ) :
    forcedStep β R A B Qk ⊆ extendWeightCoeffSet β R A B normFn Qk := Set.subset_union_left

/-- `Qk` is contained in `extendWeightCoeffSet β R A B normFn Qk`. -/
theorem subset_extendWeightCoeffSet (β : ℂ) (R : Subring ℂ) (A B : Set ℂ)
    (normFn : ℂ → ℝ) (Qk : Set ℂ) :
    Qk ⊆ extendWeightCoeffSet β R A B normFn Qk :=
  (subset_forcedStep β R A B Qk).trans (forcedStep_subset_extendWeightCoeffSet β R A B normFn Qk)

/-- Sequence of interim weight-coefficient sets generated by iterating `extendWeightCoeffSet` from
`{0}` with scoring function `normFn : ℂ → ℝ`. -/
def algorithmTwoSeq (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) (normFn : ℂ → ℝ) : ℕ → Set ℂ
  | 0 => {0}
  | k + 1 => extendWeightCoeffSet β R A B normFn (algorithmTwoSeq β R A B normFn k)

/-- Initial set `algorithmTwoSeq β R A B normFn 0 = {0}`. -/
@[simp, grind =] theorem algorithmTwoSeq_zero (β : ℂ) (R : Subring ℂ) (A B : Set ℂ)
    (normFn : ℂ → ℝ) : algorithmTwoSeq β R A B normFn 0 = {0} := rfl

/-- Recursive step of `algorithmTwoSeq`. -/
@[simp, grind =] theorem algorithmTwoSeq_succ (β : ℂ) (R : Subring ℂ) (A B : Set ℂ)
    (normFn : ℂ → ℝ) (k : ℕ) :
    algorithmTwoSeq β R A B normFn (k + 1) =
      extendWeightCoeffSet β R A B normFn (algorithmTwoSeq β R A B normFn k) := rfl

/-- For `β ≠ 0`, finite alphabets `A` and `B` with `B ⊆ R`, and `CoversMod β R A`, iterating
`extendWeightCoeffSet` with any scoring function `normFn : ℂ → ℝ` produces a valid Phase 1
sequence `IsPhaseOneSeq β R A B`. -/
theorem isPhaseOneSeq_algorithmTwoSeq {β : ℂ} (hβ : β ≠ 0) {R : Subring ℂ} {A B : Set ℂ}
    (hA : A.Finite) (hB : B.Finite) (hBR : B ⊆ (R : Set ℂ)) (hcov : CoversMod β R A)
    (normFn : ℂ → ℝ) : IsPhaseOneSeq β R A B (algorithmTwoSeq β R A B normFn) := by
  let Qseq := algorithmTwoSeq β R A B normFn
  have hcand_sub : ∀ k, Qseq (k + 1) ⊆ Qseq k ∪ ⋃ x ∈ B + Qseq k, phaseOneCandSet β R A x := by
    intro k q hq
    rcases hq with (hqk | ⟨x, hx, hsing⟩) | ⟨x, hx, _, hqx, _⟩
    · exact Or.inl hqk
    · exact Or.inr (Set.mem_biUnion hx (hsing.symm ▸ Set.mem_singleton q))
    · exact Or.inr (Set.mem_biUnion hx hqx)
  have hsubR : ∀ k, Qseq k ⊆ (R : Set ℂ) := by
    intro k
    induction k with
    | zero =>
      dsimp [Qseq]
      rw [Set.singleton_subset_iff]
      exact R.zero_mem
    | succ k ih =>
      intro q hq
      rcases hcand_sub k hq with hqk | hcand
      · exact ih hqk
      · obtain ⟨_, ⟨x, _, rfl⟩, _, ⟨_, rfl⟩, hqx⟩ := hcand
        exact hqx.1
  have hfin : ∀ k, (Qseq k).Finite := by
    intro k
    induction k with
    | zero => exact Set.finite_singleton 0
    | succ k ih =>
      exact (ih.union ((hB.add ih).biUnion fun x _ ↦ phaseOneCandSet_finite hβ hA x)).subset
        (hcand_sub k)
  refine ⟨rfl, hfin, fun k ↦ subset_extendWeightCoeffSet β R A B normFn (Qseq k), hcand_sub,
    fun k x hx ↦ ?_⟩
  obtain ⟨b, hb, q, hq, rfl⟩ := hx
  have hxR : b + q ∈ R := R.add_mem (hBR hb) (hsubR k hq)
  by_cases hdisj : Disjoint (phaseOneCandSet β R A (b + q)) (forcedStep β R A B (Qseq k))
  · obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := (phaseOneCandSet β R A (b + q)).exists_min_image normFn
      (phaseOneCandSet_finite hβ hA (b + q)) (phaseOneCandSet_nonempty hcov hxR)
    exact ⟨q₀, hq₀_mem, Or.inr ⟨b + q, Set.add_mem_add hb hq, hdisj, hq₀_mem, hq₀_min⟩⟩
  · obtain ⟨q₀, hq₀_cand, hq₀_forced⟩ := Set.not_disjoint_iff.mp hdisj
    exact ⟨q₀, hq₀_cand, Or.inl hq₀_forced⟩

/-- Specialization of `algorithmTwoSeq` scoring candidates by complex modulus `‖·‖`. -/
noncomputable def algorithmTwoAbsSeq (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) : ℕ → Set ℂ :=
  algorithmTwoSeq β R A B (fun q ↦ ‖q‖)

/-- Definitional unfolding of `algorithmTwoAbsSeq`. -/
lemma algorithmTwoAbsSeq_def (β : ℂ) (R : Subring ℂ) (A B : Set ℂ) :
    algorithmTwoAbsSeq β R A B = algorithmTwoSeq β R A B (fun q ↦ ‖q‖) := rfl

/-- `algorithmTwoAbsSeq` satisfies `IsPhaseOneSeq` whenever `β ≠ 0`, `A` and `B` are finite,
`B ⊆ R`, and `CoversMod β R A`. -/
theorem isPhaseOneSeq_algorithmTwoAbsSeq {β : ℂ} (hβ : β ≠ 0) {R : Subring ℂ} {A B : Set ℂ}
    (hA : A.Finite) (hB : B.Finite) (hBR : B ⊆ (R : Set ℂ)) (hcov : CoversMod β R A) :
    IsPhaseOneSeq β R A B (algorithmTwoAbsSeq β R A B) :=
  isPhaseOneSeq_algorithmTwoSeq hβ hA hB hBR hcov _

/-- Extension of `betaNorm hω` from `Algebra.adjoin ℤ ({ω} : Set ℂ)` to `ℂ`, taking value `0`
outside `Algebra.adjoin ℤ ({ω} : Set ℂ)`. -/
noncomputable def betaNormTotal {ω : ℂ} (hω : IsIntegral ℤ ω) (q : ℂ) : ℝ :=
  @dite ℝ (q ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (Classical.propDecidable _)
    (fun hq ↦ betaNorm hω ⟨q, hq⟩) (fun _ ↦ 0)

/-- Definitional unfolding of `betaNormTotal`. -/
lemma betaNormTotal_def {ω : ℂ} (hω : IsIntegral ℤ ω) (q : ℂ) :
    betaNormTotal hω q =
      @dite ℝ (q ∈ Algebra.adjoin ℤ ({ω} : Set ℂ)) (Classical.propDecidable _)
        (fun hq ↦ betaNorm hω ⟨q, hq⟩) (fun _ ↦ 0) := rfl

/-- On `Algebra.adjoin ℤ ({ω} : Set ℂ)`, `betaNormTotal hω` coincides with `betaNorm hω`. -/
@[simp] theorem betaNormTotal_coe {ω : ℂ} (hω : IsIntegral ℤ ω)
    (q : Algebra.adjoin ℤ ({ω} : Set ℂ)) :
    betaNormTotal hω (q : ℂ) = betaNorm hω q := by
  simp [betaNormTotal, q.2]

/-- Specialization of `algorithmTwoSeq` over `ℤ[ω]` scoring candidates by `betaNormTotal hω`
(which specializes to the `β`-norm on `ℤ[β]` when `ω = β`). -/
noncomputable def algorithmTwoBetaNormSeq {ω : ℂ} (hω : IsIntegral ℤ ω) (β : ℂ)
    (A B : Set ℂ) : ℕ → Set ℂ :=
  algorithmTwoSeq β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A B (betaNormTotal hω)

/-- Definitional unfolding of `algorithmTwoBetaNormSeq`. -/
lemma algorithmTwoBetaNormSeq_def {ω : ℂ} (hω : IsIntegral ℤ ω) (β : ℂ) (A B : Set ℂ) :
    algorithmTwoBetaNormSeq hω β A B =
      algorithmTwoSeq β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A B (betaNormTotal hω) := rfl

/-- `algorithmTwoBetaNormSeq` satisfies `IsPhaseOneSeq` over `ℤ[ω]` whenever `β ≠ 0`, `A` and `B`
are finite, `B ⊆ ℤ[ω]`, and `CoversMod β (Algebra.adjoin ℤ {ω}).toSubring A`. -/
theorem isPhaseOneSeq_algorithmTwoBetaNormSeq {ω : ℂ} (hω : IsIntegral ℤ ω) {β : ℂ} (hβ : β ≠ 0)
    {A B : Set ℂ} (hA : A.Finite) (hB : B.Finite)
    (hB_sub : B ⊆ (Algebra.adjoin ℤ ({ω} : Set ℂ) : Set ℂ))
    (hcov : CoversMod β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A) :
    IsPhaseOneSeq β (Algebra.adjoin ℤ ({ω} : Set ℂ)).toSubring A B
      (algorithmTwoBetaNormSeq hω β A B) :=
  isPhaseOneSeq_algorithmTwoSeq hβ hA hB hB_sub hcov _

/-- Specialization of the Phase 2 one-step greedy selection `minimalSet` scoring candidates by
`betaNormTotal hω` over `ℤ[ω]` (which specializes to the `β`-norm on `ℤ[β]` when `ω = β`). -/
noncomputable def minimalSetBetaNorm {ω : ℂ} (hω : IsIntegral ℤ ω) (β : ℂ) (A : Set ℂ) (w₀ : ℂ)
    (QCarry QPrev : Finset ℂ) : Finset ℂ :=
  minimalSet β A w₀ QCarry QPrev (fun _ q ↦ betaNormTotal hω q)

/-- Definitional unfolding of `minimalSetBetaNorm`. -/
lemma minimalSetBetaNorm_def {ω : ℂ} (hω : IsIntegral ℤ ω) (β : ℂ) (A : Set ℂ) (w₀ : ℂ)
    (QCarry QPrev : Finset ℂ) :
    minimalSetBetaNorm hω β A w₀ QCarry QPrev =
      minimalSet β A w₀ QCarry QPrev (fun _ q ↦ betaNormTotal hω q) := rfl

/-- `minimalSetBetaNorm` returns a subset of the previous candidate set `QPrev`. -/
theorem minimalSetBetaNorm_subset {ω : ℂ} (hω : IsIntegral ℤ ω) (β : ℂ) (A : Set ℂ) (w₀ : ℂ)
    (QCarry QPrev : Finset ℂ) :
    minimalSetBetaNorm hω β A w₀ QCarry QPrev ⊆ QPrev :=
  minimalSet_subset β A w₀ QCarry QPrev _

/-- `minimalSetBetaNorm` preserves the covering property of `QPrev` over `w₀ + QCarry` modulo `β`
into `A`. -/
theorem minimalSetBetaNorm_covers {ω : ℂ} (hω : IsIntegral ℤ ω) {β : ℂ} {A : Set ℂ} {w₀ : ℂ}
    {QCarry QPrev : Finset ℂ}
    (hcov : ∀ qPrev ∈ QCarry, ∃ qCur ∈ QPrev, w₀ + qPrev - β * qCur ∈ A) :
    ∀ qPrev ∈ QCarry,
      ∃ qCur ∈ minimalSetBetaNorm hω β A w₀ QCarry QPrev, w₀ + qPrev - β * qCur ∈ A :=
  minimalSet_covers _ hcov

/-- Iterating `minimalSet` with tie-breaking score `betaNormTotal hω` from any `Q₀` covering
`B + Q₀` into `A + β • Q₀` produces a valid Phase 2 family `IsPhaseTwoFamily β A B Q₀`. -/
theorem isPhaseTwoFamily_minimalSetBetaNorm {ω : ℂ} (hω : IsIntegral ℤ ω) {β : ℂ} {A B : Set ℂ}
    {Q₀ : Finset ℂ}
    (hQ₀ : ∀ b ∈ B, ∀ qPrev ∈ Q₀, ∃ qCur ∈ Q₀, b + qPrev - β * qCur ∈ A) :
    IsPhaseTwoFamily β A B Q₀ (minimalSetFamily β A Q₀ (fun _ q ↦ betaNormTotal hω q)) :=
  isPhaseTwoFamily_minimalSetFamily _ hQ₀

/-- Iterating `minimalSet` with tie-breaking score `betaNormTotal hω` from any finite
weight-coefficient set `Q₀` satisfying `IsWeightCoeffSet β A B (Q₀ : Set ℂ)` produces a valid
Phase 2 family. -/
theorem isPhaseTwoFamily_minimalSetBetaNorm_of_isWeightCoeffSet {ω : ℂ} (hω : IsIntegral ℤ ω)
    {β : ℂ} {A B : Set ℂ} {Q₀ : Finset ℂ} (hQ₀ : IsWeightCoeffSet β A B (Q₀ : Set ℂ)) :
    IsPhaseTwoFamily β A B Q₀ (minimalSetFamily β A Q₀ (fun _ q ↦ betaNormTotal hω q)) :=
  isPhaseTwoFamily_minimalSetFamily_of_isWeightCoeffSet _ hQ₀

end NormGuidedExtensions

section Counterexample

private def p1AZ : Finset ℤ := {0, 1, 3, 4, 5, 6, 7}
private def p1BZ : Finset ℤ := Finset.Icc 0 14
private def p1CandZ (x : ℤ) : Finset ℤ :=
  (Finset.Icc (-5) 3).filter (fun z ↦ x + 3 * z ∈ p1AZ)

private lemma isExpanding_neg_three : IsExpanding (-3 : ℂ) := by
  refine ⟨⟨Polynomial.X + Polynomial.C 3, Polynomial.monic_X_add_C 3, by simp⟩, fun γ hγ ↦ ?_⟩
  obtain ⟨q, hq⟩ := minpoly.dvd ℚ (-3 : ℂ)
    (p := Polynomial.X + Polynomial.C (3 : ℚ)) (by simp)
  have h0 : (Polynomial.aeval γ) (Polynomial.X + Polynomial.C (3 : ℚ)) = 0 := by
    rw [hq, map_mul, (Polynomial.mem_rootSet.mp hγ).2, zero_mul]
  have hγ3 : γ + 3 = 0 := by simpa using h0
  rw [show γ = -3 by linear_combination hγ3]; norm_num

private lemma adjoin_neg_three_eq_intRange :
    (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ) : Set ℂ) = Set.range ((↑) : ℤ → ℂ) := by
  rw [← polyRepSet_int_eq_adjoin (-3)]
  ext x; refine ⟨?_, fun ⟨n, hn⟩ ↦ hn ▸ ⟨0, fun _ ↦ n, fun _ _ ↦ ⟨n, rfl⟩, by simp⟩⟩
  rintro ⟨N, a, ha, rfl⟩
  choose c hc using fun i : Fin (N + 1) ↦ ha i.1 (Nat.lt_succ_iff.mp i.2)
  refine ⟨∑ i : Fin (N + 1), c i * (-3) ^ i.1, ?_⟩
  rw [← Fin.sum_univ_eq_sum_range]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i]

private lemma polyRepSet_p1A_eq :
    polyRepSet (-3) ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) =
      (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ) : Set ℂ) := by
  set A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}
  rw [adjoin_neg_three_eq_intRange]
  have hstep : ∀ (d : ℂ) {q : ℂ}, d ∈ A → q ∈ polyRepSet (-3) A →
      d + (-3) * q ∈ polyRepSet (-3) A := by
    rintro d _ hd ⟨N, a, ha, rfl⟩
    refine ⟨N + 1, fun i ↦ Nat.casesOn i d a, ?_, ?_⟩
    · rintro (_ | i) hi; exacts [hd, ha i (by omega)]
    · symm; rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [Nat.rec_zero, pow_zero, mul_one]
      rw [add_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change a i * (-3) ^ (i + 1) = -3 * (a i * (-3) ^ i); ring
  have hint : ∀ (m : ℕ) (n : ℤ), n.natAbs ≤ m → (n : ℂ) ∈ polyRepSet (-3) A := by
    intro m; induction m with
    | zero =>
      intro n hn; obtain rfl : n = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hn)
      exact ⟨0, 0, fun _ _ ↦ by simp [A], by simp⟩
    | succ m ih =>
      intro n hn
      rcases le_or_gt n.natAbs m with hle | hgt; · exact ih n hle
      have h1 : (1 : ℂ) ∈ polyRepSet (-3) A := ⟨0, fun _ ↦ 1, fun _ _ ↦ by simp [A], by simp⟩
      have h2 : (2 : ℂ) ∈ polyRepSet (-3) A := by
        rw [show (2 : ℂ) = 5 + (-3) * 1 by norm_num]; exact hstep 5 (by simp [A]) h1
      by_cases hsmall : n.natAbs ≤ 2
      · have hcases : n = -2 ∨ n = -1 ∨ n = 1 ∨ n = 2 := by omega
        rcases hcases with rfl | rfl | rfl | rfl
        · rw [show ((-2 : ℤ) : ℂ) = 1 + (-3) * 1 by norm_num]; exact hstep 1 (by simp [A]) h1
        · rw [show ((-1 : ℤ) : ℂ) = 5 + (-3) * 2 by norm_num]; exact hstep 5 (by simp [A]) h2
        · simpa using h1
        · simpa using h2
      · let r : ℤ := if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else 5
        let q : ℤ := (r - n) / 3
        have hrA : (r : ℂ) ∈ A := by dsimp only [r]; split_ifs <;> simp [A]
        have hqn : n = r - 3 * q ∧ q.natAbs ≤ m := by dsimp only [r, q]; omega
        have hcast : (n : ℂ) = (r : ℂ) + (-3) * (q : ℂ) := by rw [hqn.1]; push_cast; ring
        exact hcast ▸ hstep r hrA (ih q hqn.2)
  ext x; refine ⟨?_, fun ⟨n, hn⟩ ↦ hn ▸ hint n.natAbs n le_rfl⟩
  rintro ⟨N, a, ha, rfl⟩
  have hsub : A ⊆ Set.range ((↑) : ℤ → ℂ) := by
    rintro z (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩, ⟨5, by simp⟩, ⟨6, by simp⟩,
      ⟨7, by simp⟩]
  rw [← adjoin_neg_three_eq_intRange, ← polyRepSet_int_eq_adjoin (-3)]
  exact ⟨N, a, fun i hi ↦ hsub (ha i hi), rfl⟩

private lemma p1B_eq :
    ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) + ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) =
      ↑(p1BZ.image ((↑) : ℤ → ℂ)) := by
  set A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}
  have hA : A = ↑(p1AZ.image ((↑) : ℤ → ℂ)) := by ext z; simp [A, p1AZ]
  ext z; refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp (hA ▸ hz₁)
    obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp (hA ▸ hz₂)
    have hb : a₁ + a₂ ∈ p1BZ :=
      (by decide : ∀ x ∈ p1AZ, ∀ y ∈ p1AZ, x + y ∈ p1BZ) a₁ ha₁ a₂ ha₂
    simpa using Finset.mem_coe.mpr (Finset.mem_image_of_mem ((↑) : ℤ → ℂ) hb)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ :=
      (by decide : ∀ b ∈ p1BZ, ∃ x ∈ p1AZ, ∃ y ∈ p1AZ, x + y = b) b hb
    exact ⟨a₁, hA ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha₁),
      a₂, hA ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha₂), by push_cast; rfl⟩

private lemma phaseOneCandSet_p1_eq {x : ℤ} (hx : x ∈ Finset.Icc (-3) 16) :
    phaseOneCandSet (-3) (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ)).toSubring
      ({0, 1, 3, 4, 5, 6, 7} : Set ℂ) (x : ℂ) = ↑((p1CandZ x).image ((↑) : ℤ → ℂ)) := by
  set A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}
  have hA : A = ↑(p1AZ.image ((↑) : ℤ → ℂ)) := by ext z; simp [A, p1AZ]
  ext z; simp only [mem_phaseOneCandSet_iff, Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨hzR, a, ha, heq⟩ ↦ ?_, fun ⟨q, hq, hz⟩ ↦ ?_⟩
  · have hzR' : z ∈ (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ) : Set ℂ) := hzR
    obtain ⟨q, rfl⟩ := adjoin_neg_three_eq_intRange ▸ hzR'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (hA ▸ ha)
    have hxq : d = x + 3 * q := by
      have : (x : ℂ) = ((d - 3 * q : ℤ) : ℂ) := by push_cast; linear_combination heq
      have := Int.cast_injective this; omega
    have hd_bd : 0 ≤ d ∧ d ≤ 7 := (by decide : ∀ u ∈ p1AZ, 0 ≤ u ∧ u ≤ 7) d hd
    have hq_bd : q ∈ Finset.Icc (-5) 3 := by rw [Finset.mem_Icc] at hx ⊢; omega
    exact ⟨q, Finset.mem_filter.mpr ⟨hq_bd, hxq ▸ hd⟩, rfl⟩
  · subst hz; obtain ⟨_, hd⟩ := Finset.mem_filter.mp hq
    exact ⟨Subalgebra.intCast_mem _ q, ((x + 3 * q : ℤ) : ℂ),
      hA ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd), by push_cast; ring⟩

private lemma extendWeightCoeffSet_p1_eq (normFn : ℂ → ℝ) (Q S : Finset ℤ)
    (hQI : ∀ q ∈ Q, q ∈ Finset.Icc (-3) 2) (hQS : ∀ q ∈ Q, q ∈ S)
    (hf : ∀ s ∈ S, s ∈ Q ∨ ∃ b ∈ p1BZ, ∃ q ∈ Q, p1CandZ (b + q) = {s})
    (hh : ∀ b ∈ p1BZ, ∀ q ∈ Q, ∃ s ∈ S, s ∈ p1CandZ (b + q)) :
    extendWeightCoeffSet (-3) (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ)).toSubring
      ({0, 1, 3, 4, 5, 6, 7} : Set ℂ)
      (({0, 1, 3, 4, 5, 6, 7} : Set ℂ) + ({0, 1, 3, 4, 5, 6, 7} : Set ℂ)) normFn
      ↑(Q.image ((↑) : ℤ → ℂ)) = ↑(S.image ((↑) : ℤ → ℂ)) := by
  set R := (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ)).toSubring
  set A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}; set B : Set ℂ := A + A
  set Qk : Set ℂ := ↑(Q.image ((↑) : ℤ → ℂ)); set Sk : Set ℂ := ↑(S.image ((↑) : ℤ → ℂ))
  have hBQ : ∀ x ∈ B + Qk, ∃ b ∈ p1BZ, ∃ q ∈ Q,
      x = ((b + q : ℤ) : ℂ) ∧ b + q ∈ Finset.Icc (-3) 16 := by
    rintro _ ⟨zb, hzb, zq, hzq, rfl⟩
    dsimp only [B, A] at hzb; rw [p1B_eq] at hzb
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzb)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzq)
    refine ⟨b, hb, q, hq, by push_cast; rfl, ?_⟩
    have hb' := Finset.mem_Icc.mp hb; have hq' := Finset.mem_Icc.mp (hQI q hq)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hF : forcedStep (-3) R A B Qk = Sk := by
    ext z; simp only [mem_forcedStep_iff]; refine ⟨?_, fun hz ↦ ?_⟩
    · rintro (hzQ | ⟨x, hx, hsing⟩)
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzQ)
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hQS q hq))
      · obtain ⟨b, hb, q, hq, rfl, hbq⟩ := hBQ x hx
        obtain ⟨s, hsS, hsC⟩ := hh b hb q hq
        have hs_mem : (s : ℂ) ∈ phaseOneCandSet (-3) R A ((b + q : ℤ) : ℂ) := by
          rw [phaseOneCandSet_p1_eq hbq]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsC)
        rw [hsing, Set.mem_singleton_iff] at hs_mem
        exact hs_mem ▸ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsS)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
      rcases hf s hs with hsQ | ⟨b, hb, q, hq, hsing⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsQ))
      · refine Or.inr ⟨((b + q : ℤ) : ℂ), ?_, ?_⟩
        · have hbB : (b : ℂ) ∈ B := by
            dsimp only [B, A]; rw [p1B_eq]
            exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb)
          convert Set.add_mem_add hbB
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hq)) using 1
          push_cast; rfl
        · have hb' := Finset.mem_Icc.mp hb; have hq' := Finset.mem_Icc.mp (hQI q hq)
          rw [phaseOneCandSet_p1_eq (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), hsing]; simp
  ext z; rw [mem_extendWeightCoeffSet_iff, hF]
  refine ⟨fun h ↦ h.elim id fun ⟨x, hx, hdisj, _, _⟩ ↦ ?_, Or.inl⟩
  obtain ⟨b, hb, q, hq, rfl, hbq⟩ := hBQ x hx
  obtain ⟨s, hsS, hsC⟩ := hh b hb q hq
  refine (Set.disjoint_left.mp hdisj ?_
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsS))).elim
  rw [phaseOneCandSet_p1_eq hbq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hsC)

/-- End-to-end Phase 1 and Phase 2 zero-preservation counterexample on `β = -3`,
`A = {0, 1, 3, 4, 5, 6, 7}`, and `B = A + A`: `β` is expanding, `0 ∈ A ⊂ B`, and
`polyRepSet (-3) A = ℤ[β]`, yet for every Phase 1 `normFn` and every Phase 2 `score`,
`algorithmTwoSeq` stabilizes at step `2` (and step `3`) with limit `Q₀ = {-3, -2, -1, 0, 1, 2}`
and `minimalSetFamily` stabilizes at depth `1` with `{1}` on `(0, 0)`, so the extracted map fails
`IsWeightFunction` and its local conversion fails `IsDigitSetConversion`. -/
theorem ewm_converges_not_isWeightFunction
    (normFn : ℂ → ℝ) (score : Finset ℂ → ℂ → ℝ) :
    let A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}; let B : Set ℂ := A + A
    let R : Subring ℂ := (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ)).toSubring
    let Q₀ : Finset ℂ := {-3, -2, -1, 0, 1, 2}
    IsExpanding (-3 : ℂ) ∧ (0 : ℂ) ∈ A ∧ A ⊂ B ∧
    polyRepSet (-3) A = (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ) : Set ℂ) ∧
    PhaseOneConvergesAt (algorithmTwoSeq (-3) R A B normFn) 2 ∧
    PhaseOneConvergesAt (algorithmTwoSeq (-3) R A B normFn) 3 ∧
    algorithmTwoSeq (-3) R A B normFn 2 = (Q₀ : Set ℂ) ∧
    algorithmTwoSeq (-3) R A B normFn 3 = (Q₀ : Set ℂ) ∧
    IsWeightCoeffSet (-3) A B (Q₀ : Set ℂ) ∧
    PhaseTwoConvergesAt B (minimalSetFamily (-3) A Q₀ score) 1 ∧
    minimalSetFamily (-3) A Q₀ score 1 (fun _ ↦ 0) = {1} ∧
    ¬ IsWeightFunction (-3) A B (Q₀ : Set ℂ) 2
        (phaseTwoWeightFunction (minimalSetFamily (-3) A Q₀ score) 1) ∧
    ¬ IsDigitSetConversion (-3) B A (localConversionOfWeight (-3) 2
        (phaseTwoWeightFunction (minimalSetFamily (-3) A Q₀ score) 1)) := by
  dsimp only
  set A : Set ℂ := {0, 1, 3, 4, 5, 6, 7}; set B : Set ℂ := A + A
  set R : Subring ℂ := (Algebra.adjoin ℤ ({(-3 : ℂ)} : Set ℂ)).toSubring
  set Q₀ : Finset ℂ := {-3, -2, -1, 0, 1, 2}
  have hAB : A ⊂ B := Set.ssubset_iff_subset_ne.mpr
    ⟨fun a ha ↦ ⟨a, ha, 0, by simp [A], by simp⟩, fun h ↦ by
      have h2B : (2 : ℂ) ∈ B := ⟨1, by simp [A], 1, by simp [A], by norm_num⟩
      have h2A : (2 : ℂ) ∈ A := h ▸ h2B
      norm_num [A] at h2A⟩
  let Q1Z : Finset ℤ := {-3, -2, -1, 0, 1}
  let Q2Z : Finset ℤ := {-3, -2, -1, 0, 1, 2}
  have hQ0 : algorithmTwoSeq (-3) R A B normFn 0 = ↑(({0} : Finset ℤ).image ((↑) : ℤ → ℂ)) := by
    simp
  have hQ1 : algorithmTwoSeq (-3) R A B normFn 1 = ↑(Q1Z.image ((↑) : ℤ → ℂ)) := by
    rw [algorithmTwoSeq_succ, hQ0]
    exact extendWeightCoeffSet_p1_eq normFn {0} Q1Z (by decide) (by decide) (by decide) (by decide)
  have hQ2 : algorithmTwoSeq (-3) R A B normFn 2 = ↑(Q2Z.image ((↑) : ℤ → ℂ)) := by
    rw [algorithmTwoSeq_succ, hQ1]
    exact extendWeightCoeffSet_p1_eq normFn Q1Z Q2Z (by decide) (by decide) (by decide) (by decide)
  have hQ3 : algorithmTwoSeq (-3) R A B normFn 3 = ↑(Q2Z.image ((↑) : ℤ → ℂ)) := by
    rw [algorithmTwoSeq_succ, hQ2]
    exact extendWeightCoeffSet_p1_eq normFn Q2Z Q2Z (by decide) (by decide) (by decide) (by decide)
  have hQ4 : algorithmTwoSeq (-3) R A B normFn 4 = ↑(Q2Z.image ((↑) : ℤ → ℂ)) := by
    rw [algorithmTwoSeq_succ, hQ3]
    exact extendWeightCoeffSet_p1_eq normFn Q2Z Q2Z (by decide) (by decide) (by decide) (by decide)
  have hQ2_eq : (↑(Q2Z.image ((↑) : ℤ → ℂ)) : Set ℂ) = (Q₀ : Set ℂ) := by
    ext z; simp [Q2Z, Q₀]
  obtain ⟨hwc, hconv2, h00, hnwf, hndc⟩ :=
    phaseTwoConvergesAt_minimalSetFamily_not_isWeightFunction score
  exact ⟨isExpanding_neg_three, by simp [A], hAB, polyRepSet_p1A_eq,
    hQ3.trans hQ2.symm, hQ4.trans hQ3.symm,
    hQ2.trans hQ2_eq, hQ3.trans hQ2_eq, hwc, hconv2, h00, hnwf, hndc⟩

end Counterexample

end Papers.arxiv_1801_01062
