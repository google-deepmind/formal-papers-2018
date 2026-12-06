module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Christine E. Heitsch,
   "Deconvolving RNA Base Pairing Signals", arXiv:1801.03055 (v2),
   https://arxiv.org/abs/1801.03055, DOI: https://doi.org/10.1007/s11538-020-00804-0. Original
   paper copyright (c) 2018-2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Topology.ContinuousOn
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# RNA Secondary Structure Ensembles, Boltzmann Distributions, and Total Variation Distance

Formalizes the combinatorial carriers, Boltzmann ensemble probabilities, F-measure structure
comparison, total variation distance lower bounds, and continuous pseudoenergy fixed-point
existence from Sections 2 and 3 of Torin Greenwood and Christine E. Heitsch, *Deconvolving RNA
base pairing signals* (`arXiv:1801.03055v2`).

## Main declarations

- `SecondaryStructure`: pseudoknot-free (non-crossing) RNA secondary structures on `Fin n`,
  equipped with scoped `DecidableEq`, `Fintype`, and `Nonempty` instances.
- `PairingProfile`, `SecondaryStructure.isPaired`, `SecondaryStructure.pairingProfile`, and
  `exists_secondaryStructure_of_even_paired`: binary nucleotide-pairing profiles and realization
  of any even-count profile by a non-crossing secondary structure.
- `pairedCount`, `pairedDiffCount`, `pairedSymmDiffCount`, `pairedCount_add_pairedDiffCount`:
  paired-nucleotide counts `[\#bp](A)`, `[\#bp](A - B)`, `[\#bp](A \Delta B)`, and their
  set-theoretic conservation identity.
- `fMeasure`, `closerToLeft`: F-measure similarity between secondary structures and strict
  two-class separation (`fMeasure_lt_one_of_ne`).
- `boltzmannGasConstant`, `defaultTemperature`, `partitionFunction`, `boltzmannProb`,
  `boltzmannPMF`: Boltzmann distribution over finite state spaces (Section 2.1, Eq. (1)).
- `bimodalTargetMeasure`, `twoClassTVD`, `twoClassTVD_le_tvDist_bimodal`,
  `twoClassTVD_le_threeClassTVD`: two-class total variation contraction bounds (Section 2.4).
- `exists_zero_twoClassTVD_of_continuous`: intermediate-value existence of a conformational ratio
  with zero two-class total variation distance for continuous pseudoenergy models.

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`):
  - Section 2.1 (Eq. (1)): `boltzmannGasConstant`, `defaultTemperature`, `partitionFunction`,
    `boltzmannProb`, `boltzmannPMF`.
  - Section 2.4: `fMeasure`, `closerToLeft`, `bimodalTargetMeasure`, `twoClassTVD`,
    `twoClassTVD_le_tvDist_bimodal`, `twoClassTVD_le_threeClassTVD`.
  - Section 3: `exists_zero_twoClassTVD_of_continuous`.
  - Section 4: `pairedCount`, `pairedDiffCount`, `pairedSymmDiffCount`, and
    `pairedCount_add_pairedDiffCount`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1801_03055

/-! ### RNA Secondary Structures and Pairing Profiles -/

/-- A pseudoknot-free (non-crossing) RNA secondary structure on a sequence of length `n`,
represented by a finite set of ordered base pairs `(i, j)` with `i < j` such that distinct base
pairs have disjoint endpoints and no two base pairs cross (`i < k < j < l`). -/
@[ext]
structure SecondaryStructure (n : ℕ) where
  /-- The finite set of ordered base pairs `(i, j)` with `i < j`. -/
  pairs : Finset (Fin n × Fin n)
  /-- Every base pair `(i, j)` is strictly ordered (`i < j`). -/
  lt_of_mem : ∀ p ∈ pairs, p.1 < p.2
  /-- Distinct base pairs share no nucleotide endpoints. -/
  disjoint_endpoints : ∀ p ∈ pairs, ∀ q ∈ pairs, p ≠ q →
    p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2
  /-- No two base pairs cross (`i < k < j < l`). -/
  noncrossing : ∀ p ∈ pairs, ∀ q ∈ pairs, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)

/-- Decidable equality on `SecondaryStructure n` inherited from equality of `pairs`. -/
scoped instance instDecidableEqSecondaryStructure (n : ℕ) : DecidableEq (SecondaryStructure n) :=
  fun S T ↦ decidable_of_iff (S.pairs = T.pairs) SecondaryStructure.ext_iff.symm

/-- Finiteness of the set of pseudoknot-free RNA secondary structures of length `n`. -/
noncomputable scoped instance instFintypeSecondaryStructure (n : ℕ) :
    Fintype (SecondaryStructure n) := by
  classical
  let PSet := { P : Finset (Fin n × Fin n) //
    (∀ p ∈ P, p.1 < p.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
    (∀ p ∈ P, ∀ q ∈ P, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2)) }
  exact Fintype.ofEquiv PSet
    { toFun := fun P ↦ ⟨P.1, P.2.1, P.2.2.1, P.2.2.2⟩
      invFun := fun S ↦ ⟨S.pairs, S.lt_of_mem, S.disjoint_endpoints, S.noncrossing⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The empty (completely unpaired) RNA secondary structure of length `n`. -/
def SecondaryStructure.empty (n : ℕ) : SecondaryStructure n where
  pairs := ∅
  lt_of_mem := by simp
  disjoint_endpoints := by simp
  noncrossing := by simp

/-- Every sequence length `n` admits at least the empty secondary structure. -/
scoped instance instNonemptySecondaryStructure (n : ℕ) : Nonempty (SecondaryStructure n) :=
  ⟨SecondaryStructure.empty n⟩

/-- Binary nucleotide-pairing profile of length `n` (`true` if paired, `false` if unpaired). -/
abbrev PairingProfile (n : ℕ) := Fin n → Bool

/-- Whether nucleotide `i` participates in a base pair of `S`. -/
def SecondaryStructure.isPaired {n : ℕ} (S : SecondaryStructure n) (i : Fin n) : Bool :=
  decide (∃ p ∈ S.pairs, p.1 = i ∨ p.2 = i)

lemma SecondaryStructure.isPaired_iff {n : ℕ} (S : SecondaryStructure n) (i : Fin n) :
    S.isPaired i = true ↔ ∃ p ∈ S.pairs, p.1 = i ∨ p.2 = i := by
  unfold SecondaryStructure.isPaired
  exact decide_eq_true_iff

lemma SecondaryStructure.isPaired_fst {n : ℕ} (S : SecondaryStructure n)
    {p : Fin n × Fin n} (hp : p ∈ S.pairs) : S.isPaired p.1 = true :=
  (S.isPaired_iff p.1).2 ⟨p, hp, Or.inl rfl⟩

lemma SecondaryStructure.isPaired_snd {n : ℕ} (S : SecondaryStructure n)
    {p : Fin n × Fin n} (hp : p ∈ S.pairs) : S.isPaired p.2 = true :=
  (S.isPaired_iff p.2).2 ⟨p, hp, Or.inr rfl⟩

/-- The binary pairing profile induced by a secondary structure `S`. -/
def SecondaryStructure.pairingProfile {n : ℕ} (S : SecondaryStructure n) : PairingProfile n :=
  fun i ↦ S.isPaired i

@[simp]
lemma SecondaryStructure.pairingProfile_apply {n : ℕ} (S : SecondaryStructure n) (i : Fin n) :
    S.pairingProfile i = S.isPaired i := by
  unfold SecondaryStructure.pairingProfile
  rfl

/-! ### Base-Pair and Paired-Nucleotide Counts -/

/-- Number of paired nucleotides (`x i = true`) in a pairing profile `x`, denoted `[\#bp](A)`. -/
def pairedCount {n : ℕ} (x : PairingProfile n) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true).card

/-- Unfolding lemma for `pairedCount`. -/
theorem pairedCount_def {n : ℕ} (x : PairingProfile n) :
    pairedCount x = (Finset.univ.filter fun i ↦ x i = true).card := by
  unfold pairedCount
  rfl

/-- Number of paired nucleotides in a secondary structure `S`, denoted `[\#bp](S)`. -/
def SecondaryStructure.pairedCount {n : ℕ} (S : SecondaryStructure n) : ℕ :=
  Papers.arxiv_1801_03055.pairedCount S.pairingProfile

/-- Each base pair in a secondary structure contributes two distinct paired nucleotides, so
`S.pairedCount = 2 * S.pairs.card`. -/
theorem SecondaryStructure.pairedCount_eq_two_mul_card {n : ℕ} (S : SecondaryStructure n) :
    S.pairedCount = 2 * S.pairs.card := by
  let f : S.pairs ⊕ S.pairs → Fin n := fun
    | Sum.inl p => p.1.1
    | Sum.inr p => p.1.2
  have hf_inj : Function.Injective f := by
    intro a b hab
    cases a with
    | inl p =>
      cases b with
      | inl q =>
        by_cases hpq : p = q
        · exact congrArg Sum.inl hpq
        · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
          exact False.elim ((S.disjoint_endpoints p.1 p.2 q.1 q.2 hpq').1 hab)
      | inr q =>
        by_cases hpq : p = q
        · rw [hpq] at hab
          exact False.elim ((S.lt_of_mem q.1 q.2).ne hab)
        · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
          exact False.elim ((S.disjoint_endpoints p.1 p.2 q.1 q.2 hpq').2.1 hab)
    | inr p =>
      cases b with
      | inl q =>
        by_cases hpq : p = q
        · rw [hpq] at hab
          exact False.elim ((S.lt_of_mem q.1 q.2).ne hab.symm)
        · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
          exact False.elim ((S.disjoint_endpoints p.1 p.2 q.1 q.2 hpq').2.2.1 hab)
      | inr q =>
        by_cases hpq : p = q
        · exact congrArg Sum.inr hpq
        · have hpq' : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
          exact False.elim ((S.disjoint_endpoints p.1 p.2 q.1 q.2 hpq').2.2.2 hab)
  have himg : Finset.univ.image f = Finset.univ.filter fun i ↦ S.pairingProfile i = true := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      SecondaryStructure.pairingProfile_apply, SecondaryStructure.isPaired_iff]
    constructor
    · rintro ⟨a, rfl⟩
      cases a with
      | inl p => exact ⟨p.1, p.2, Or.inl rfl⟩
      | inr p => exact ⟨p.1, p.2, Or.inr rfl⟩
    · rintro ⟨p, hp, rfl | rfl⟩
      · exact ⟨Sum.inl ⟨p, hp⟩, rfl⟩
      · exact ⟨Sum.inr ⟨p, hp⟩, rfl⟩
  unfold SecondaryStructure.pairedCount Papers.arxiv_1801_03055.pairedCount
  rw [← himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_sum,
    Fintype.card_coe, two_mul]

/-- Any pairing profile `x` with an even number of paired nucleotides is realized by a
pseudoknot-free secondary structure (constructed by pairing consecutive paired indices in
increasing order `(i_{2k}, i_{2k+1})`). -/
theorem exists_secondaryStructure_of_even_paired {n : ℕ} (x : PairingProfile n)
    (heven : Even (pairedCount x)) :
    ∃ S : SecondaryStructure n, S.pairingProfile = x := by
  let U : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = true
  obtain ⟨m, hm⟩ := heven
  have hcard : U.card = 2 * m := by
    change (Finset.univ.filter fun i ↦ x i = true).card = m + m at hm
    change (Finset.univ.filter fun i ↦ x i = true).card = 2 * m
    omega
  let e : Fin U.card ↪o Fin n := U.orderEmbOfFin rfl
  let idxA (k : Fin m) : Fin U.card := ⟨2 * k.1, by have := k.2; omega⟩
  let idxB (k : Fin m) : Fin U.card := ⟨2 * k.1 + 1, by have := k.2; omega⟩
  let pairOf (k : Fin m) : Fin n × Fin n := (e (idxA k), e (idxB k))
  let P : Finset (Fin n × Fin n) := Finset.univ.image pairOf
  have hlt : ∀ p ∈ P, p.1 < p.2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    refine e.lt_iff_lt.mpr ?_
    change 2 * k.1 < 2 * k.1 + 1
    omega
  have hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2 := by
    intro p hp q hq hpq
    rcases Finset.mem_image.mp hp with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨k₂, _, rfl⟩
    have hk : k₁.1 ≠ k₂.1 := fun h ↦ hpq (by congr 1; exact Fin.ext h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> have h' := Fin.ext_iff.mp (e.injective h)
    · change 2 * k₁.1 = 2 * k₂.1 at h'; omega
    · change 2 * k₁.1 = 2 * k₂.1 + 1 at h'; omega
    · change 2 * k₁.1 + 1 = 2 * k₂.1 at h'; omega
    · change 2 * k₁.1 + 1 = 2 * k₂.1 + 1 at h'; omega
  have hnc : ∀ p ∈ P, ∀ q ∈ P, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2) := by
    intro p hp q hq ⟨h1, h2, _⟩
    rcases Finset.mem_image.mp hp with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hq with ⟨k₂, _, rfl⟩
    have h1' : 2 * k₁.1 < 2 * k₂.1 := e.lt_iff_lt.mp h1
    have h2' : 2 * k₂.1 < 2 * k₁.1 + 1 := e.lt_iff_lt.mp h2
    omega
  refine ⟨⟨P, hlt, hdisj, hnc⟩, ?_⟩
  ext i
  rw [SecondaryStructure.pairingProfile_apply, Bool.eq_iff_iff, SecondaryStructure.isPaired_iff]
  constructor
  · rintro ⟨p, hp, hpi⟩
    rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩
    have hiU : i ∈ (U : Set (Fin n)) := by
      rcases hpi with rfl | rfl
      · exact Finset.orderEmbOfFin_mem U rfl (idxA k)
      · exact Finset.orderEmbOfFin_mem U rfl (idxB k)
    exact (Finset.mem_filter.mp hiU).2
  · intro hxi
    have hiU : i ∈ (U : Set (Fin n)) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
    rw [← Finset.range_orderEmbOfFin U rfl] at hiU
    rcases hiU with ⟨idx, rfl⟩
    have hidx2 : idx.1 / 2 < m := by have := idx.2; omega
    refine ⟨pairOf ⟨idx.1 / 2, hidx2⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    by_cases hmod : idx.1 % 2 = 0
    · left
      exact congrArg e (Fin.ext (by change 2 * (idx.1 / 2) = idx.1; omega))
    · right
      exact congrArg e (Fin.ext (by change 2 * (idx.1 / 2) + 1 = idx.1; omega))

/-- Number of nucleotides paired in `x` (`x i = true`) and unpaired in `y` (`y i = false`),
denoted `[\#bp](A - B)`. -/
def pairedDiffCount {n : ℕ} (x y : PairingProfile n) : ℕ :=
  (Finset.univ.filter fun i ↦ x i = true ∧ y i = false).card

/-- Unfolding lemma for `pairedDiffCount`. -/
theorem pairedDiffCount_def {n : ℕ} (x y : PairingProfile n) :
    pairedDiffCount x y = (Finset.univ.filter fun i ↦ x i = true ∧ y i = false).card := by
  unfold pairedDiffCount
  rfl

/-- Number of nucleotides whose pairing status differs between `x` and `y`, denoted
`[\#bp](A \Delta B) = [\#bp](A - B) + [\#bp](B - A)`. -/
def pairedSymmDiffCount {n : ℕ} (x y : PairingProfile n) : ℕ :=
  pairedDiffCount x y + pairedDiffCount y x

/-- Unfolding lemma for `pairedSymmDiffCount`. -/
theorem pairedSymmDiffCount_def {n : ℕ} (x y : PairingProfile n) :
    pairedSymmDiffCount x y = pairedDiffCount x y + pairedDiffCount y x := by
  unfold pairedSymmDiffCount
  rfl

/-- Set-theoretic conservation identity `[\#bp](A) + [\#bp](B - A) = [\#bp](B) + [\#bp](A - B)`
for binary pairing profiles (Section 4). -/
theorem pairedCount_add_pairedDiffCount {n : ℕ} (x y : PairingProfile n) :
    pairedCount x + pairedDiffCount y x = pairedCount y + pairedDiffCount x y := by
  rw [pairedCount_def, pairedCount_def, pairedDiffCount_def, pairedDiffCount_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> simp

/-- Symmetry of the symmetric difference count `[\#bp](A \Delta B) = [\#bp](B \Delta A)`. -/
theorem pairedSymmDiffCount_comm {n : ℕ} (x y : PairingProfile n) :
    pairedSymmDiffCount x y = pairedSymmDiffCount y x := by
  rw [pairedSymmDiffCount_def, pairedSymmDiffCount_def, Nat.add_comm]

/-- `[\#bp](A \Delta B)` equals the number of positions `i` where `x i ≠ y i`. -/
theorem pairedSymmDiffCount_eq_card_filter_ne {n : ℕ} (x y : PairingProfile n) :
    pairedSymmDiffCount x y = (Finset.univ.filter fun i ↦ x i ≠ y i).card := by
  rw [pairedSymmDiffCount_def, pairedDiffCount_def, pairedDiffCount_def,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> simp

/-- At most `n` positions can differ between two pairing profiles of length `n`. -/
theorem pairedSymmDiffCount_le {n : ℕ} (x y : PairingProfile n) :
    pairedSymmDiffCount x y ≤ n := by
  rw [pairedSymmDiffCount_eq_card_filter_ne]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `[\#bp](A - B) ≤ [\#bp](A \Delta B)`. -/
theorem pairedDiffCount_le_pairedSymmDiffCount {n : ℕ} (x y : PairingProfile n) :
    pairedDiffCount x y ≤ pairedSymmDiffCount x y := by
  rw [pairedSymmDiffCount_def]
  exact Nat.le_add_right _ _

/-! ### F-measure and Two-Class Structure Separation -/

/-- F-measure (Sørensen–Dice similarity) between two secondary structures `A` and `B`, defined as
`2 |A.pairs ∩ B.pairs| / (|A.pairs| + |B.pairs|)` when `|A.pairs| + |B.pairs| > 0`, and `1`
when both structures have zero base pairs. -/
noncomputable def fMeasure {n : ℕ} (A B : SecondaryStructure n) : ℝ :=
  if A.pairs.card + B.pairs.card = 0 then 1
  else (2 * ((A.pairs ∩ B.pairs).card : ℝ)) / ((A.pairs.card : ℝ) + (B.pairs.card : ℝ))

@[simp]
lemma fMeasure_self {n : ℕ} (A : SecondaryStructure n) : fMeasure A A = 1 := by
  unfold fMeasure
  split_ifs with h
  · rfl
  · have hcard : (A.pairs.card : ℝ) ≠ 0 := by
      have : A.pairs.card ≠ 0 := by omega
      exact_mod_cast this
    simp only [Finset.inter_self, ← two_mul]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), div_self hcard]

/-- Symmetry of F-measure: `fMeasure A B = fMeasure B A`. -/
theorem fMeasure_comm {n : ℕ} (A B : SecondaryStructure n) : fMeasure A B = fMeasure B A := by
  unfold fMeasure
  have h1 : A.pairs.card + B.pairs.card = B.pairs.card + A.pairs.card := Nat.add_comm _ _
  simp only [h1, Finset.inter_comm]
  split_ifs
  · rfl
  · ring

/-- Nonnegativity of F-measure: `0 ≤ fMeasure A B`. -/
theorem fMeasure_nonneg {n : ℕ} (A B : SecondaryStructure n) : 0 ≤ fMeasure A B := by
  unfold fMeasure
  split_ifs
  · positivity
  · positivity

/-- Upper bound `fMeasure A B ≤ 1`. -/
theorem fMeasure_le_one {n : ℕ} (A B : SecondaryStructure n) : fMeasure A B ≤ 1 := by
  unfold fMeasure
  split_ifs with h
  · exact le_rfl
  · have hden : (0 : ℝ) < (A.pairs.card : ℝ) + (B.pairs.card : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_one hden]
    have hc1 : (A.pairs ∩ B.pairs).card ≤ A.pairs.card :=
      Finset.card_le_card Finset.inter_subset_left
    have hc2 : (A.pairs ∩ B.pairs).card ≤ B.pairs.card :=
      Finset.card_le_card Finset.inter_subset_right
    have hc : 2 * (A.pairs ∩ B.pairs).card ≤ A.pairs.card + B.pairs.card := by omega
    exact_mod_cast hc

/-- Distinct secondary structures have F-measure strictly less than `1`. -/
theorem fMeasure_lt_one_of_ne {n : ℕ} {A B : SecondaryStructure n} (hAB : A ≠ B) :
    fMeasure A B < 1 := by
  have hpairs : A.pairs ≠ B.pairs := fun h ↦ hAB (SecondaryStructure.ext h)
  have hne : A.pairs.card + B.pairs.card ≠ 0 := by
    intro h0
    have hA : A.pairs = ∅ := Finset.card_eq_zero.mp (by omega)
    have hB : B.pairs = ∅ := Finset.card_eq_zero.mp (by omega)
    exact hpairs (hA.trans hB.symm)
  unfold fMeasure
  simp only [hne, ↓reduceIte]
  have hden : (0 : ℝ) < (A.pairs.card : ℝ) + (B.pairs.card : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hne
  rw [div_lt_one hden]
  have hlt : 2 * (A.pairs ∩ B.pairs).card < A.pairs.card + B.pairs.card := by
    by_cases hsub : A.pairs ⊆ B.pairs
    · have hssub : A.pairs ⊂ B.pairs := lt_of_le_of_ne hsub hpairs
      have hc1 : (A.pairs ∩ B.pairs).card ≤ A.pairs.card :=
        Finset.card_le_card Finset.inter_subset_left
      have hc2 : (A.pairs ∩ B.pairs).card < B.pairs.card := by
        rw [Finset.inter_eq_left.mpr hsub]
        exact Finset.card_lt_card hssub
      omega
    · have hssub : A.pairs ∩ B.pairs ⊂ A.pairs := by
        refine lt_of_le_of_ne Finset.inter_subset_left fun heq ↦ hsub ?_
        rw [← heq]
        exact Finset.inter_subset_right
      have hc1 : (A.pairs ∩ B.pairs).card < A.pairs.card := Finset.card_lt_card hssub
      have hc2 : (A.pairs ∩ B.pairs).card ≤ B.pairs.card :=
        Finset.card_le_card Finset.inter_subset_right
      omega
  exact_mod_cast hlt

/-- Predicate expressing that `S` is strictly closer to `A` than to `B` under F-measure
(`fMeasure S B < fMeasure S A`), defining the two-class partition in Section 2.4. -/
def closerToLeft {n : ℕ} (A B S : SecondaryStructure n) : Prop :=
  fMeasure S B < fMeasure S A

/-- For `A ≠ B`, `A` is strictly closer to `A` than to `B` under F-measure. -/
theorem closerToLeft_left {n : ℕ} {A B : SecondaryStructure n} (hAB : A ≠ B) :
    closerToLeft A B A := by
  unfold closerToLeft
  rw [fMeasure_self]
  exact fMeasure_lt_one_of_ne hAB

/-- `B` is never strictly closer to `A` than to `B` under F-measure. -/
theorem not_closerToLeft_right {n : ℕ} (A B : SecondaryStructure n) :
    ¬ closerToLeft A B B := by
  unfold closerToLeft
  rw [fMeasure_self]
  exact not_lt.mpr (fMeasure_le_one B A)

/-- The two F-measure preference classes `{S | closerToLeft A B S}` and
`{S | closerToLeft B A S}` are disjoint. -/
theorem closerToLeft_asymm {n : ℕ} {A B S : SecondaryStructure n}
    (h : closerToLeft A B S) : ¬ closerToLeft B A S :=
  lt_asymm h

/-! ### Boltzmann Distribution (Section 2.1, Eq. (1)) -/

/-- Thermodynamic gas constant `R = 0.001987` kcal/(mol·K) (Section 2.1). -/
noncomputable def boltzmannGasConstant : ℝ := 1987 / 1000000

/-- Default physiological temperature `T = 310` K (Section 2.1). -/
def defaultTemperature : ℝ := 310

/-- Partition function `Z = ∑_S exp(-E(S) / RT)` over a finite state space `α`. -/
noncomputable def partitionFunction {α : Type*} [Fintype α] (E : α → ℝ) (RT : ℝ) : ℝ :=
  ∑ S : α, Real.exp (-E S / RT)

/-- Unfolding lemma for `partitionFunction`. -/
theorem partitionFunction_def {α : Type*} [Fintype α] (E : α → ℝ) (RT : ℝ) :
    partitionFunction E RT = ∑ S : α, Real.exp (-E S / RT) := by
  unfold partitionFunction
  rfl

/-- Boltzmann probability `P(S) = exp(-E(S) / RT) / Z` (Section 2.1, Eq. (1)). -/
noncomputable def boltzmannProb {α : Type*} [Fintype α] (E : α → ℝ) (RT : ℝ) (S : α) : ℝ :=
  Real.exp (-E S / RT) / partitionFunction E RT

/-- Unfolding lemma for `boltzmannProb`. -/
theorem boltzmannProb_def {α : Type*} [Fintype α] (E : α → ℝ) (RT : ℝ) (S : α) :
    boltzmannProb E RT S = Real.exp (-E S / RT) / partitionFunction E RT := by
  unfold boltzmannProb
  rfl

/-- Boltzmann probability measure `∑_S P(S) • δ_S` on a finite measurable space `α`. -/
noncomputable def boltzmannPMF {α : Type*} [Fintype α] [MeasurableSpace α]
    (E : α → ℝ) (RT : ℝ) : MeasureTheory.Measure α :=
  ∑ S : α, ENNReal.ofReal (boltzmannProb E RT S) • MeasureTheory.Measure.dirac S

/-- Unfolding lemma for `boltzmannPMF`. -/
theorem boltzmannPMF_def {α : Type*} [Fintype α] [MeasurableSpace α]
    (E : α → ℝ) (RT : ℝ) :
    boltzmannPMF E RT =
      ∑ S : α, ENNReal.ofReal (boltzmannProb E RT S) • MeasureTheory.Measure.dirac S := by
  unfold boltzmannPMF
  rfl

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → MeasureTheory.Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Positivity of the partition function on any nonempty finite state space. -/
theorem partitionFunction_pos {α : Type*} [Fintype α] [Nonempty α] (E : α → ℝ) (RT : ℝ) :
    0 < partitionFunction E RT :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Nonnegativity of Boltzmann probabilities. -/
theorem boltzmannProb_nonneg {α : Type*} [Fintype α] (E : α → ℝ) (RT : ℝ) (S : α) :
    0 ≤ boltzmannProb E RT S :=
  div_nonneg (Real.exp_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- Every Boltzmann probability is at most `1`. -/
theorem boltzmannProb_le_one {α : Type*} [Fintype α] (E : α → ℝ) (RT : ℝ) (S : α) :
    boltzmannProb E RT S ≤ 1 := by
  rw [boltzmannProb_def, partitionFunction_def]
  exact div_le_one_of_le₀
    (Finset.single_le_sum (f := fun T ↦ Real.exp (-E T / RT))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ S))
    (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)

/-- The Boltzmann probabilities over a nonempty finite state space sum to `1`. -/
theorem sum_boltzmannProb_eq_one {α : Type*} [Fintype α] [Nonempty α] (E : α → ℝ) (RT : ℝ) :
    ∑ S : α, boltzmannProb E RT S = 1 := by
  simp only [boltzmannProb_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (partitionFunction_pos E RT).ne'

/-- `boltzmannPMF E RT` is a probability measure whenever `α` is nonempty. -/
theorem isProbabilityMeasure_boltzmannPMF {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] (E : α → ℝ) (RT : ℝ) :
    MeasureTheory.IsProbabilityMeasure (boltzmannPMF E RT) where
  measure_univ := by
    rw [boltzmannPMF_def, measure_finset_sum_apply]
    simp only [smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ boltzmannProb_nonneg E RT S),
      sum_boltzmannProb_eq_one, ENNReal.ofReal_one]

/-- Real-valued measure of a finite subset `s : Finset α` under `boltzmannPMF E RT`. -/
theorem boltzmannPMF_real_finset {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (E : α → ℝ) (RT : ℝ) (s : Finset α) :
    (boltzmannPMF E RT).real (s : Set α) = ∑ S ∈ s, boltzmannProb E RT S := by
  classical
  have hterm : ∀ S : α,
      (ENNReal.ofReal (boltzmannProb E RT S) • MeasureTheory.Measure.dirac S) (s : Set α) =
        if S ∈ s then ENNReal.ofReal (boltzmannProb E RT S) else 0 := by
    intro S
    rw [smul_apply, smul_eq_mul]
    by_cases hS : S ∈ s
    · have hS' : S ∈ (s : Set α) := hS
      simp [MeasureTheory.Measure.dirac_apply_of_mem hS', hS]
    · have hS' : S ∉ (s : Set α) := hS
      rw [MeasureTheory.Measure.dirac_apply' _ (Finset.measurableSet s),
        Set.indicator_of_notMem hS', mul_zero]
      simp [hS]
  have hmeas : (boltzmannPMF E RT) (s : Set α) =
      ENNReal.ofReal (∑ S ∈ s, boltzmannProb E RT S) := by
    rw [boltzmannPMF_def, measure_finset_sum_apply]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ boltzmannProb_nonneg E RT S)]
  simp [MeasureTheory.Measure.real, hmeas,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun S _ ↦ boltzmannProb_nonneg E RT S)]

/-- For `0 < RT`, two states have equal Boltzmann probability if and only if they have equal
energy. -/
theorem boltzmannProb_eq_iff_energy_eq {α : Type*} [Fintype α] (E : α → ℝ) {RT : ℝ}
    (hRT : 0 < RT) (S T : α) :
    boltzmannProb E RT S = boltzmannProb E RT T ↔ E S = E T := by
  have : Nonempty α := ⟨S⟩
  have hZ : partitionFunction E RT ≠ 0 := (partitionFunction_pos E RT).ne'
  rw [boltzmannProb_def, boltzmannProb_def, div_left_inj₀ hZ,
    le_antisymm_iff, Real.exp_le_exp, Real.exp_le_exp, ← le_antisymm_iff,
    div_left_inj₀ hRT.ne', neg_inj]

/-- For `0 < RT`, `boltzmannProb E RT S ≤ boltzmannProb E RT T` if and only if `E T ≤ E S`. -/
theorem boltzmannProb_le_iff_energy_ge {α : Type*} [Fintype α] (E : α → ℝ) {RT : ℝ}
    (hRT : 0 < RT) (S T : α) :
    boltzmannProb E RT S ≤ boltzmannProb E RT T ↔ E T ≤ E S := by
  have : Nonempty α := ⟨S⟩
  have hZ : 0 < partitionFunction E RT := partitionFunction_pos E RT
  rw [boltzmannProb_def, boltzmannProb_def, div_le_div_iff_of_pos_right hZ,
    Real.exp_le_exp, div_le_div_iff_of_pos_right hRT, neg_le_neg_iff]

/-! ### Total Variation Distance and Two-Class Contraction (Section 2.4) -/

/-- Bimodal target distribution `p δ_A + (1 - p) δ_B` supported on states `A` and `B`
(Section 2.4). -/
noncomputable def bimodalTargetMeasure {α : Type*} [MeasurableSpace α] (A B : α) (p : ℝ) :
    MeasureTheory.Measure α :=
  ENNReal.ofReal p • MeasureTheory.Measure.dirac A +
    ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac B

/-- Unfolding lemma for `bimodalTargetMeasure`. -/
theorem bimodalTargetMeasure_def {α : Type*} [MeasurableSpace α] (A B : α) (p : ℝ) :
    bimodalTargetMeasure A B p =
      ENNReal.ofReal p • MeasureTheory.Measure.dirac A +
        ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac B := by
  unfold bimodalTargetMeasure
  rfl

/-- For `p ∈ [0, 1]`, the bimodal target mixture `p δ_A + (1 - p) δ_B` is a probability
measure. -/
theorem isProbabilityMeasure_bimodalTargetMeasure {α : Type*} [MeasurableSpace α]
    (A B : α) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (bimodalTargetMeasure A B p) where
  measure_univ := by
    rw [bimodalTargetMeasure_def]
    simp only [add_apply, smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp.1 (sub_nonneg.mpr hp.2)]
    norm_num

/-- Two-class total variation distance `|p - \hat{p}|` between Bernoulli parameters `p` and
`\hat{p}` (Section 2.4). -/
def twoClassTVD (p pHat : ℝ) : ℝ :=
  |p - pHat|

/-- Unfolding lemma for `twoClassTVD`. -/
theorem twoClassTVD_def (p pHat : ℝ) : twoClassTVD p pHat = |p - pHat| := by
  unfold twoClassTVD
  rfl

/-- Two-class total variation distance `|p - ν(C_A)|` lower-bounds the full total variation
distance between the bimodal target measure `p δ_A + (1 - p) δ_B` and any finite measure `ν`
whenever `C_A` is measurable with `A ∈ C_A` and `B ∉ C_A`. -/
theorem twoClassTVD_le_tvDist_bimodal {α : Type*} [MeasurableSpace α]
    {A B : α} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {C_A : Set α} (hCA_meas : MeasurableSet C_A) (hA : A ∈ C_A) (hB : B ∉ C_A)
    (ν : MeasureTheory.Measure α) [MeasureTheory.IsFiniteMeasure ν] :
    twoClassTVD p (ν.real C_A) ≤ MeasureTheory.tvDist (bimodalTargetMeasure A B p) ν := by
  have : MeasureTheory.IsProbabilityMeasure (bimodalTargetMeasure A B p) :=
    isProbabilityMeasure_bimodalTargetMeasure A B hp
  have hB_dirac : (MeasureTheory.Measure.dirac B) C_A = 0 := by
    rw [MeasureTheory.Measure.dirac_apply' _ hCA_meas, Set.indicator_of_notMem hB]
  have htarget : (bimodalTargetMeasure A B p).real C_A = p := by
    rw [bimodalTargetMeasure_def]
    simp [MeasureTheory.Measure.real, MeasureTheory.Measure.dirac_apply_of_mem hA,
      hB_dirac, ENNReal.toReal_ofReal hp.1]
  rw [twoClassTVD_def]
  calc
    |p - ν.real C_A| = |(bimodalTargetMeasure A B p).real C_A - ν.real C_A| := by rw [htarget]
    _ ≤ MeasureTheory.tvDist (bimodalTargetMeasure A B p) ν :=
      MeasureTheory.abs_measureReal_sub_le_tvDist hCA_meas

/-- Reducing a three-class partition `(C_A, C_B, (C_A ∪ C_B)ᶜ)` into two classes `(C_A, C_Aᶜ)`
strictly or weakly decreases total variation distance (Section 2.4):
`|p - ν(C_A)| ≤ (1 / 2) * (|p - ν(C_A)| + |(1 - p) - ν(C_B)| + ν((C_A ∪ C_B)ᶜ))`. -/
theorem twoClassTVD_le_threeClassTVD {α : Type*} [MeasurableSpace α]
    {C_A C_B : Set α} (hCA : MeasurableSet C_A) (hCB : MeasurableSet C_B)
    (hdisj : Disjoint C_A C_B) (p : ℝ)
    (ν : MeasureTheory.Measure α) [MeasureTheory.IsProbabilityMeasure ν] :
    twoClassTVD p (ν.real C_A) ≤
      (1 / 2 : ℝ) * (twoClassTVD p (ν.real C_A) + twoClassTVD (1 - p) (ν.real C_B) +
        ν.real (C_A ∪ C_B)ᶜ) := by
  have hsum : ν.real C_A + ν.real C_B + ν.real (C_A ∪ C_B)ᶜ = 1 := by
    rw [← MeasureTheory.measureReal_union hdisj hCB]
    exact MeasureTheory.probReal_add_probReal_compl (hCA.union hCB)
  have hnonneg : 0 ≤ ν.real (C_A ∪ C_B)ᶜ := MeasureTheory.measureReal_nonneg
  rw [twoClassTVD_def, twoClassTVD_def]
  rcases le_total 0 (p - ν.real C_A) with h1 | h1 <;>
    rcases le_total 0 ((1 - p) - ν.real C_B) with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2]
    linarith
  · rw [abs_of_nonneg h1, abs_of_nonpos h2]
    linarith
  · rw [abs_of_nonpos h1, abs_of_nonneg h2]
    linarith
  · rw [abs_of_nonpos h1, abs_of_nonpos h2]
    linarith

/-! ### Continuous Pseudoenergy Zero-TVD Existence (Section 3) -/

private lemma continuousOn_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (I : Set ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) I) :
    ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuousOn_const
  | insert a s ha ih =>
    have ha_cont : ContinuousOn (f a) I := hf a (Finset.mem_insert_self a s)
    have hs_cont : ContinuousOn (fun p ↦ ∑ i ∈ s, f i p) I :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : ContinuousOn (fun p ↦ f a p + ∑ i ∈ s, f i p) I := ha_cont.add hs_cont
    simpa [Finset.sum_insert ha] using hadd

/-- For any continuous family of pseudoenergies `E(S, p)` on `p ∈ [0, 1]`, there exists a target
conformational ratio `p₀ ∈ [0, 1]` whose two-class total variation distance vanishes (Section 3). -/
theorem exists_zero_twoClassTVD_of_continuous {α : Type*} [Fintype α] [Nonempty α]
    (RT : ℝ) (C_A : Set α) [DecidablePred (· ∈ C_A)]
    (E : α → ℝ → ℝ) (hE : ∀ S : α, ContinuousOn (E S) (Set.Icc (0 : ℝ) 1)) :
    ∃ p₀ ∈ Set.Icc (0 : ℝ) 1,
      twoClassTVD p₀
        (∑ S ∈ Finset.univ.filter (· ∈ C_A), boltzmannProb (fun X ↦ E X p₀) RT S) = 0 := by
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let w : α → ℝ → ℝ := fun S p ↦ Real.exp (-E S p / RT)
  have hw_cont : ∀ S : α, ContinuousOn (w S) I := fun S ↦
    Real.continuous_exp.comp_continuousOn ((hE S).neg.div_const RT)
  have hZ_cont : ContinuousOn (fun p ↦ partitionFunction (fun X ↦ E X p) RT) I := by
    simpa [partitionFunction_def] using
      continuousOn_finset_sum Finset.univ w I fun S _ ↦ hw_cont S
  have hprob_cont : ∀ S : α, ContinuousOn (fun p ↦ boltzmannProb (fun X ↦ E X p) RT S) I := by
    intro S
    have hdiv : ContinuousOn
        (fun p ↦ Real.exp (-E S p / RT) / partitionFunction (fun X ↦ E X p) RT) I :=
      (hw_cont S).div hZ_cont fun p _ ↦ (partitionFunction_pos _ RT).ne'
    simpa [boltzmannProb_def] using hdiv
  let pHat : ℝ → ℝ := fun p ↦
    ∑ S ∈ Finset.univ.filter (· ∈ C_A), boltzmannProb (fun X ↦ E X p) RT S
  have hpHat_cont : ContinuousOn pHat I :=
    continuousOn_finset_sum _ _ I fun S _ ↦ hprob_cont S
  let g : ℝ → ℝ := fun p ↦ pHat p - p
  have hg_cont : ContinuousOn g I := hpHat_cont.sub continuousOn_id
  have hg0 : 0 ≤ g 0 := by
    have hp0 : 0 ≤ pHat 0 := Finset.sum_nonneg fun S _ ↦ boltzmannProb_nonneg _ RT S
    dsimp [g]
    linarith
  have hg1 : g 1 ≤ 0 := by
    have hp1 : pHat 1 ≤ 1 := by
      calc
        pHat 1 ≤ ∑ S : α, boltzmannProb (fun X ↦ E X 1) RT S :=
          Finset.sum_le_univ_sum_of_nonneg fun S ↦ boltzmannProb_nonneg _ RT S
        _ = 1 := sum_boltzmannProb_eq_one _ RT
    dsimp [g]
    linarith
  obtain ⟨p₀, hp₀I, hgp₀⟩ :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont ⟨hg1, hg0⟩
  refine ⟨p₀, hp₀I, ?_⟩
  have heq : pHat p₀ = p₀ := sub_eq_zero.mp hgp₀
  rw [twoClassTVD_def,
    show (∑ S ∈ Finset.univ.filter (· ∈ C_A), boltzmannProb (fun X ↦ E X p₀) RT S) = pHat p₀
      from rfl,
    heq, sub_self, abs_zero]

private def witnessStructA4 : SecondaryStructure 4 where
  pairs := {(0, 1)}
  lt_of_mem := by decide
  disjoint_endpoints := by decide
  noncrossing := by decide

private def witnessStructB4 : SecondaryStructure 4 where
  pairs := {(0, 1), (2, 3)}
  lt_of_mem := by decide
  disjoint_endpoints := by decide
  noncrossing := by decide

/-- Non-vacuity witness for `SecondaryStructure`, `closerToLeft`, `twoClassTVD_le_tvDist_bimodal`,
and `twoClassTVD_le_threeClassTVD` on two distinct nonempty length-4 secondary structures. -/
theorem exists_secondaryStructure_twoClassTVD_witness :
    let _ : MeasurableSpace (SecondaryStructure 4) := ⊤
    ∃ (A B : SecondaryStructure 4) (p : ℝ),
      A.pairs.Nonempty ∧ B.pairs.Nonempty ∧ A ≠ B ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧
      closerToLeft A B A ∧ ¬ closerToLeft A B B ∧
      Disjoint {S : SecondaryStructure 4 | closerToLeft A B S}
        {S : SecondaryStructure 4 | closerToLeft B A S} ∧
      ∀ (ν : MeasureTheory.Measure (SecondaryStructure 4))
        [MeasureTheory.IsProbabilityMeasure ν],
        let C_A : Set (SecondaryStructure 4) := {S | closerToLeft A B S}
        let C_B : Set (SecondaryStructure 4) := {S | closerToLeft B A S}
        twoClassTVD p (ν.real C_A) ≤
          MeasureTheory.tvDist (bimodalTargetMeasure A B p) ν ∧
        twoClassTVD p (ν.real C_A) ≤
          (1 / 2 : ℝ) * (twoClassTVD p (ν.real C_A) + twoClassTVD (1 - p) (ν.real C_B) +
            ν.real (C_A ∪ C_B)ᶜ) := by
  let _ : MeasurableSpace (SecondaryStructure 4) := ⊤
  have hAB : witnessStructA4 ≠ witnessStructB4 := by
    intro h
    have hmem : ((2 : Fin 4), (3 : Fin 4)) ∈ witnessStructB4.pairs := by decide
    rw [← h] at hmem
    revert hmem
    decide
  refine ⟨witnessStructA4, witnessStructB4, 1 / 2, by decide, by decide, hAB,
    ⟨by norm_num, by norm_num⟩, closerToLeft_left hAB, not_closerToLeft_right _ _,
    Set.disjoint_left.mpr (fun _ h1 h2 ↦ closerToLeft_asymm h1 h2), fun ν _ ↦ ?_⟩
  have hCA : MeasurableSet
      {S : SecondaryStructure 4 | closerToLeft witnessStructA4 witnessStructB4 S} :=
    MeasurableSet.of_discrete
  have hCB : MeasurableSet
      {S : SecondaryStructure 4 | closerToLeft witnessStructB4 witnessStructA4 S} :=
    MeasurableSet.of_discrete
  exact ⟨twoClassTVD_le_tvDist_bimodal (p := 1 / 2) ⟨by norm_num, by norm_num⟩ hCA
      (closerToLeft_left hAB) (not_closerToLeft_right _ _) ν,
    twoClassTVD_le_threeClassTVD hCA hCB
      (Set.disjoint_left.mpr fun _ h1 h2 ↦ closerToLeft_asymm h1 h2) (1 / 2) ν⟩

end Papers.arxiv_1801_03055
