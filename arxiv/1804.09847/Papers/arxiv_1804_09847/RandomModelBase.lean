module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allysa Lumley, "Complex Moments and the
   distribution of Values of $L(1,\chi_D)$ over Function Fields with Applications to Class
   Numbers", arXiv:1804.09847, https://arxiv.org/abs/1804.09847, DOI:
   https://doi.org/10.1112/S0025579318000396. Original paper copyright (c) 2018 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.PolyPrimeSums
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

import Mathlib.Probability.Independence.Integration

/-!
# Random Model Base: Prime Variables and Multiplicative Extension

This module constructs the infinite product probability space $(\Omega_q, \mathbb{P})$ indexed by
monic irreducible polynomials $P \in \mathbb{F}_q[X]$, the independent random variables
$\mathbb{X}(P) \in \{0, 1, -1\}$, their multiplicative extension $\mathbb{X}(f)$ to monic
polynomials, and the exact expectation formula for $\mathbb{E}[\mathbb{X}(f)]$.

## Main declarations

* `Papers.arxiv_1804_09847.MonicIrred`, `Papers.arxiv_1804_09847.RandOmega`: index type and
  sample space for the random model.
* `Papers.arxiv_1804_09847.monicIrredOfNatDegree`, `Papers.arxiv_1804_09847.monicIrredUpTo`,
  `Papers.arxiv_1804_09847.summable_polyNorm_inv_sq_monicIrred`: degree-indexed prime sets
  and convergence of $\sum_P |P|^{-2}$.
* `Papers.arxiv_1804_09847.randPrimeMeasure`, `Papers.arxiv_1804_09847.randSpaceMeasure`,
  `Papers.arxiv_1804_09847.randPrimeVar`: product probability space and independent prime
  variables.
* `Papers.arxiv_1804_09847.randPolyVar`, `Papers.arxiv_1804_09847.integral_randPolyVar`:
  multiplicative extension and expectation formula.

## Source correspondence

* Section 1 (`Eq. (1.7)`, `Eq. (1.8)`): `randPrimeMeasure`, `randPrimeVar`,
  `randPolyVar`.
* Section 3.2 (`Lemma 3.5`): `integral_randPolyVar`, `integral_randPolyVar_sq`.

-/

public section

namespace Papers.arxiv_1804_09847

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Monic Irreducible Index Set and Infinite Product Probability Space -/

/-- The subtype of monic irreducible polynomials `P ∈ Fq[X]`. -/
abbrev MonicIrred (Fq : Type*) [Field Fq] := {P : Fq[X] // P.Monic ∧ Irreducible P}

/-- The canonical sample space `MonicIrred Fq → ℝ` for the random Euler product model. -/
abbrev RandOmega (Fq : Type*) [Field Fq] := MonicIrred Fq → ℝ

section MonicIrredIndex

variable (Fq : Type*) [Field Fq] [Finite Fq]

/-- The finite set of monic irreducible polynomials `P : MonicIrred Fq` of degree `d`. -/
@[expose] noncomputable def monicIrredOfNatDegree (d : ℕ) : Finset (MonicIrred Fq) :=
  (monicIrredPolysOfNatDegree Fq d).attach.map
    ⟨fun P => ⟨P.1, ((mem_monicIrredPolysOfNatDegree d).mp P.2).1,
      ((mem_monicIrredPolysOfNatDegree d).mp P.2).2.1⟩,
     fun P₁ P₂ h => by
       obtain ⟨p₁, hp₁⟩ := P₁
       obtain ⟨p₂, hp₂⟩ := P₂
       cases h
       rfl⟩

/-- The finite set of monic irreducible polynomials `P : MonicIrred Fq` of degree at most `M`. -/
noncomputable def monicIrredUpTo (M : ℕ) : Finset (MonicIrred Fq) := by
  classical exact (Finset.Icc 1 M).biUnion (monicIrredOfNatDegree Fq)

variable {Fq}

/-- Definitional unfolding of `monicIrredOfNatDegree`. -/
theorem monicIrredOfNatDegree_def (d : ℕ) :
    monicIrredOfNatDegree Fq d = (monicIrredPolysOfNatDegree Fq d).attach.map
      ⟨fun P => ⟨P.1, ((mem_monicIrredPolysOfNatDegree d).mp P.2).1,
        ((mem_monicIrredPolysOfNatDegree d).mp P.2).2.1⟩,
       fun P₁ P₂ h => by
         obtain ⟨p₁, hp₁⟩ := P₁
         obtain ⟨p₂, hp₂⟩ := P₂
         cases h
         rfl⟩ := rfl

/-- Definitional unfolding of `monicIrredUpTo`. -/
theorem monicIrredUpTo_def [DecidableEq (MonicIrred Fq)] (M : ℕ) :
    monicIrredUpTo Fq M = (Finset.Icc 1 M).biUnion (monicIrredOfNatDegree Fq) := by
  unfold monicIrredUpTo; congr 1; exact Subsingleton.elim _ _

/-- Membership in `monicIrredOfNatDegree Fq d` is equivalent to `P.1.natDegree = d`. -/
@[simp, grind =]
theorem mem_monicIrredOfNatDegree (d : ℕ) {P : MonicIrred Fq} :
    P ∈ monicIrredOfNatDegree Fq d ↔ P.1.natDegree = d := by
  simp only [monicIrredOfNatDegree_def, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists]
  constructor
  · rintro ⟨Q, hQ, hPQ⟩
    have hdeg := ((mem_monicIrredPolysOfNatDegree d).mp hQ).2.2
    rw [← congrArg Subtype.val hPQ]; exact hdeg
  · intro hdeg
    exact ⟨P.1, (mem_monicIrredPolysOfNatDegree d).mpr ⟨P.2.1, P.2.2, hdeg⟩, Subtype.ext rfl⟩

/-- `monicIrredOfNatDegree Fq 0` is empty. -/
@[simp, grind =]
theorem monicIrredOfNatDegree_zero : monicIrredOfNatDegree Fq 0 = ∅ := by
  ext P; simp [P.2.2.natDegree_pos.ne']

/-- Cardinality of `monicIrredOfNatDegree Fq d` equals `piPoly Fq d`. -/
@[simp, grind =]
theorem card_monicIrredOfNatDegree (d : ℕ) :
    (monicIrredOfNatDegree Fq d).card = piPoly Fq d := by
  rw [monicIrredOfNatDegree_def, Finset.card_map, Finset.card_attach, piPoly_def]

/-- Sets `monicIrredOfNatDegree Fq d` are pairwise disjoint across degrees. -/
theorem pairwiseDisjoint_monicIrredOfNatDegree :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (monicIrredOfNatDegree Fq) := by
  intro d₁ _ d₂ _ hne
  change Disjoint (monicIrredOfNatDegree Fq d₁) (monicIrredOfNatDegree Fq d₂)
  rw [Finset.disjoint_left]
  intro P hP₁ hP₂
  exact hne (((mem_monicIrredOfNatDegree d₁).mp hP₁).symm.trans
    ((mem_monicIrredOfNatDegree d₂).mp hP₂))

/-- Membership in `monicIrredUpTo Fq M` is equivalent to `P.1.natDegree ≤ M`. -/
@[simp, grind =]
theorem mem_monicIrredUpTo (M : ℕ) {P : MonicIrred Fq} :
    P ∈ monicIrredUpTo Fq M ↔ P.1.natDegree ≤ M := by
  classical
  simp only [monicIrredUpTo_def, Finset.mem_biUnion, Finset.mem_Icc, mem_monicIrredOfNatDegree]
  exact ⟨fun ⟨_, h, hd⟩ => hd ▸ h.2, fun hM => ⟨P.1.natDegree, ⟨P.2.2.natDegree_pos, hM⟩, rfl⟩⟩

/-- `monicIrredUpTo Fq 0` is empty. -/
@[simp, grind =]
theorem monicIrredUpTo_zero : monicIrredUpTo Fq 0 = ∅ := by
  ext P; simp [Nat.not_le_of_gt P.2.2.natDegree_pos]

/-- `monicIrredUpTo Fq (M + 1)` splits as
`monicIrredUpTo Fq M ∪ monicIrredOfNatDegree Fq (M + 1)`. -/
theorem monicIrredUpTo_succ [DecidableEq (MonicIrred Fq)] (M : ℕ) :
    monicIrredUpTo Fq (M + 1) = monicIrredUpTo Fq M ∪ monicIrredOfNatDegree Fq (M + 1) := by
  ext P
  have := P.2.2.natDegree_pos
  simp only [mem_monicIrredUpTo, Finset.mem_union, mem_monicIrredOfNatDegree]
  omega

/-- `monicIrredUpTo Fq` is cofinal in `Finset (MonicIrred Fq)`. -/
theorem tendsto_monicIrredUpTo :
    Tendsto (monicIrredUpTo Fq) atTop (atTop : Filter (Finset (MonicIrred Fq))) := by
  classical
  rw [tendsto_atTop_atTop]
  intro s
  refine ⟨s.sup (fun P => P.1.natDegree), fun M hM P hP => ?_⟩
  exact (mem_monicIrredUpTo M).mpr
    ((Finset.le_sup (f := fun Q : MonicIrred Fq => Q.1.natDegree) hP).trans hM)

/-- Every monic irreducible polynomial over a finite field has norm at least `2`. -/
theorem two_le_polyNorm_monicIrred (P : MonicIrred Fq) : 2 ≤ polyNorm P.1 := by
  have hdeg : P.1.natDegree ≠ 0 := P.2.2.natDegree_pos.ne'
  have hcard : 2 ≤ Nat.card Fq := Finite.one_lt_card
  rw [polyNorm_of_ne_zero P.2.1.ne_zero]
  exact le_trans hcard (Nat.le_self_pow hdeg _)

/-- Every monic irreducible polynomial over a finite field has positive real norm at least `2`. -/
theorem two_le_polyNorm_monicIrred_real (P : MonicIrred Fq) : (2 : ℝ) ≤ (polyNorm P.1 : ℝ) := by
  exact_mod_cast two_le_polyNorm_monicIrred P

variable (Fq)

/-- The type `MonicIrred Fq` is countable when `Fq` is finite. -/
theorem countable_monicIrred : Countable (MonicIrred Fq) := by
  let f : MonicIrred Fq → Σ d : ℕ, {P : MonicIrred Fq // P ∈ monicIrredOfNatDegree Fq d} :=
    fun P => ⟨P.1.natDegree, ⟨P, (mem_monicIrredOfNatDegree P.1.natDegree).mpr rfl⟩⟩
  have hinj : Function.Injective f := fun P Q h =>
    congrArg (fun x : Σ d, {R : MonicIrred Fq // R ∈ monicIrredOfNatDegree Fq d} => x.2.1) h
  exact hinj.countable

variable {Fq}

/-- Summability of `|P|⁻²` over all monic irreducible polynomials `P`. -/
theorem summable_polyNorm_inv_sq_monicIrred :
    Summable (fun P : MonicIrred Fq => (polyNorm P.1 : ℝ)⁻¹ ^ 2) := by
  classical
  set q : ℝ := (Nat.card Fq : ℝ)
  have hq1 : 1 < Nat.card Fq := Finite.one_lt_card
  have hq2 : (2 : ℝ) ≤ q := by
    simpa [q] using (Nat.cast_le (α := ℝ)).mpr (by omega : 2 ≤ Nat.card Fq)
  have hq_inv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom : Summable (fun d : ℕ => q⁻¹ ^ d) :=
    summable_geometric_of_lt_one (by positivity) hq_inv
  refine summable_of_sum_le (c := ∑' d : ℕ, q⁻¹ ^ d) (fun _ => by positivity) fun s => ?_
  let M : ℕ := s.sup (fun P => P.1.natDegree)
  have hs : s ⊆ monicIrredUpTo Fq M := fun P hP =>
    (mem_monicIrredUpTo M).mpr (Finset.le_sup (f := fun Q : MonicIrred Fq => Q.1.natDegree) hP)
  have hdisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint (monicIrredOfNatDegree Fq) :=
    pairwiseDisjoint_monicIrredOfNatDegree.subset (Set.subset_univ _)
  calc ∑ P ∈ s, (polyNorm P.1 : ℝ)⁻¹ ^ 2
      ≤ ∑ P ∈ monicIrredUpTo Fq M, (polyNorm P.1 : ℝ)⁻¹ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = ∑ d ∈ Finset.Icc 1 M, ∑ P ∈ monicIrredOfNatDegree Fq d, (polyNorm P.1 : ℝ)⁻¹ ^ 2 := by
        rw [monicIrredUpTo_def, Finset.sum_biUnion hdisj]
    _ = ∑ d ∈ Finset.Icc 1 M, (piPoly Fq d : ℝ) * (q ^ d)⁻¹ ^ 2 := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have hterm : ∀ P ∈ monicIrredOfNatDegree Fq d,
            (polyNorm P.1 : ℝ)⁻¹ ^ 2 = (q ^ d)⁻¹ ^ 2 := fun P hP => by
          rw [polyNorm_of_ne_zero P.2.1.ne_zero, (mem_monicIrredOfNatDegree d).mp hP]
          push_cast; rfl
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_monicIrredOfNatDegree, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Finset.Icc 1 M, q ^ d * (q ^ d)⁻¹ ^ 2 := by
        refine Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hsub : monicIrredPolysOfNatDegree Fq d ⊆ monicPolysOfNatDegree Fq d := fun P hP => by
          obtain ⟨hPm, _, hPd⟩ := (mem_monicIrredPolysOfNatDegree d).mp hP
          exact (mem_monicPolysOfNatDegree d).mpr ⟨hPm, hPd⟩
        have hcard := Finset.card_le_card hsub
        rw [← piPoly_def, card_monicPolysOfNatDegree] at hcard
        exact (Nat.cast_le (α := ℝ)).mpr hcard |>.trans_eq (by push_cast; rfl)
    _ = ∑ d ∈ Finset.Icc 1 M, q⁻¹ ^ d := by
        refine Finset.sum_congr rfl fun d _ => ?_
        have hqd : q ^ d ≠ 0 := by positivity
        rw [inv_pow, inv_pow, ← pow_mul, show d * 2 = d + d by omega, pow_add]
        field_simp [hqd]
    _ ≤ ∑' d : ℕ, q⁻¹ ^ d := hgeom.sum_le_tsum _ fun _ _ => by positivity

end MonicIrredIndex

section RandomModelSpace

variable {Fq : Type*} [Field Fq]

/-- The local probability distribution of `\mathbb{X}(P)` on `ℝ`: mass `(1 / (|P| + 1))` at `0`
and mass `(|P| / (2 * (|P| + 1)))` at each of `1` and `-1`. -/
@[expose] noncomputable def randPrimeMeasure (P : MonicIrred Fq) : Measure ℝ :=
  ENNReal.ofReal (1 / ((polyNorm P.1 : ℝ) + 1)) • Measure.dirac 0 +
    ENNReal.ofReal ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) • Measure.dirac 1 +
    ENNReal.ofReal ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) • Measure.dirac (-1)

/-- Definitional unfolding of `randPrimeMeasure`. -/
theorem randPrimeMeasure_def (P : MonicIrred Fq) :
    randPrimeMeasure P =
      ENNReal.ofReal (1 / ((polyNorm P.1 : ℝ) + 1)) • Measure.dirac 0 +
        ENNReal.ofReal ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) • Measure.dirac 1 +
        ENNReal.ofReal ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) •
          Measure.dirac (-1) := rfl

/-- `randPrimeMeasure P` is a probability measure for every `P : MonicIrred Fq`. -/
instance instIsProbabilityMeasureRandPrimeMeasure (P : MonicIrred Fq) :
    IsProbabilityMeasure (randPrimeMeasure P) where
  measure_univ := by
    have hP : (0 : ℝ) < (polyNorm P.1 : ℝ) + 1 := by positivity
    have ha0 : 0 ≤ 1 / ((polyNorm P.1 : ℝ) + 1) := by positivity
    have ha1 : 0 ≤ (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) := by positivity
    have hsum : 1 / ((polyNorm P.1 : ℝ) + 1) +
        (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) +
        (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) = 1 := by
      field_simp [hP.ne']; ring
    rw [randPrimeMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, measure_univ, mul_one,
      measure_univ, mul_one, measure_univ, mul_one,
      ← ENNReal.ofReal_add ha0 ha1, ← ENNReal.ofReal_add (add_nonneg ha0 ha1) ha1, hsum,
      ENNReal.ofReal_one]

/-- Every function `f : ℝ → E` into a normed group is integrable with respect to
`randPrimeMeasure P`. -/
theorem integrable_randPrimeMeasure {E : Type*} [NormedAddCommGroup E] (P : MonicIrred Fq)
    (f : ℝ → E) : Integrable f (randPrimeMeasure P) := by
  rw [randPrimeMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne |>.add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne)

/-- Integration against `randPrimeMeasure P` is the weighted sum at `0`, `1`, and `-1`. -/
theorem integral_randPrimeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (P : MonicIrred Fq) (f : ℝ → E) :
    ∫ x, f x ∂(randPrimeMeasure P) =
      (1 / ((polyNorm P.1 : ℝ) + 1)) • f 0 +
        ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) • f 1 +
        ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) • f (-1) := by
  have hP0 : (0 : ℝ) ≤ 1 / ((polyNorm P.1 : ℝ) + 1) := by positivity
  have hP1 : (0 : ℝ) ≤ (polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1)) := by positivity
  have h0 : Integrable f (ENNReal.ofReal (1 / ((polyNorm P.1 : ℝ) + 1)) • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h1 : Integrable f
      (ENNReal.ofReal ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have h2 : Integrable f
      (ENNReal.ofReal ((polyNorm P.1 : ℝ) / (2 * ((polyNorm P.1 : ℝ) + 1))) •
        Measure.dirac (-1)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  rw [randPrimeMeasure_def, integral_add_measure (h0.add_measure h1) h2, integral_add_measure h0 h1,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hP0, ENNReal.toReal_ofReal hP1]

/-- The support of `randPrimeMeasure P` is contained in `{0, 1, -1}` (`compl` has measure `0`). -/
theorem randPrimeMeasure_compl_eq_zero (P : MonicIrred Fq) :
    randPrimeMeasure P ({0, 1, -1} : Set ℝ)ᶜ = 0 := by
  have h0 : (0 : ℝ) ∉ ({0, 1, -1} : Set ℝ)ᶜ := by simp
  have h1 : (1 : ℝ) ∉ ({0, 1, -1} : Set ℝ)ᶜ := by simp
  have hm1 : (-1 : ℝ) ∉ ({0, 1, -1} : Set ℝ)ᶜ := by simp
  have hm : MeasurableSet ({0, 1, -1} : Set ℝ)ᶜ :=
    ((measurableSet_singleton 0).union ((measurableSet_singleton 1).union
      (measurableSet_singleton (-1)))).compl
  rw [randPrimeMeasure_def, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
    Set.indicator_of_notMem h0, Set.indicator_of_notMem h1, Set.indicator_of_notMem hm1]
  simp

variable (Fq)

/-- The infinite product probability measure `Measure.infinitePi randPrimeMeasure` on
`RandOmega Fq`. -/
@[expose] noncomputable def randSpaceMeasure : Measure (RandOmega Fq) :=
  Measure.infinitePi (randPrimeMeasure (Fq := Fq))

/-- Definitional unfolding of `randSpaceMeasure`. -/
theorem randSpaceMeasure_def :
    randSpaceMeasure Fq = Measure.infinitePi (randPrimeMeasure (Fq := Fq)) := rfl

/-- `randSpaceMeasure Fq` is a probability measure. -/
instance instIsProbabilityMeasureRandSpaceMeasure : IsProbabilityMeasure (randSpaceMeasure Fq) := by
  rw [randSpaceMeasure_def]; infer_instance

variable {Fq}

/-- The coordinate random variable `\mathbb{X}(P)` on `RandOmega Fq`. -/
@[expose] def randPrimeVar (P : MonicIrred Fq) (ω : RandOmega Fq) : ℝ := ω P

/-- Definitional unfolding of `randPrimeVar`. -/
theorem randPrimeVar_def (P : MonicIrred Fq) (ω : RandOmega Fq) :
    randPrimeVar P ω = ω P := rfl

/-- Each `randPrimeVar P` is measurable. -/
theorem measurable_randPrimeVar (P : MonicIrred Fq) :
    Measurable (randPrimeVar (Fq := Fq) P) := measurable_pi_apply P

/-- Each `randPrimeVar P` is `AEMeasurable` under `randSpaceMeasure Fq`. -/
theorem aemeasurable_randPrimeVar (P : MonicIrred Fq) :
    AEMeasurable (randPrimeVar (Fq := Fq) P) (randSpaceMeasure Fq) :=
  (measurable_randPrimeVar P).aemeasurable

/-- Each `randPrimeVar P` is `AEStronglyMeasurable` under `randSpaceMeasure Fq`. -/
theorem aestronglyMeasurable_randPrimeVar (P : MonicIrred Fq) :
    AEStronglyMeasurable (randPrimeVar (Fq := Fq) P) (randSpaceMeasure Fq) :=
  (measurable_randPrimeVar P).aestronglyMeasurable

/-- The family `{randPrimeVar P}` is mutually independent under `randSpaceMeasure Fq`. -/
theorem iIndepFun_randPrimeVar :
    iIndepFun (fun P : MonicIrred Fq => randPrimeVar P) (randSpaceMeasure Fq) := by
  rw [randSpaceMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

/-- The pushforward of `randSpaceMeasure Fq` by `randPrimeVar P` is `randPrimeMeasure P`. -/
theorem randSpaceMeasure_map_randPrimeVar (P : MonicIrred Fq) :
    (randSpaceMeasure Fq).map (randPrimeVar P) = randPrimeMeasure P := by
  rw [randSpaceMeasure_def]; exact Measure.infinitePi_map_eval _ P

/-- Almost surely, `randPrimeVar P ω ∈ {0, 1, -1}`. -/
theorem ae_mem_randPrimeVar (P : MonicIrred Fq) :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), randPrimeVar P ω ∈ ({0, 1, -1} : Set ℝ) := by
  rw [ae_iff]
  change (randSpaceMeasure Fq) (randPrimeVar P ⁻¹' ({0, 1, -1} : Set ℝ)ᶜ) = 0
  have hm : MeasurableSet ({0, 1, -1} : Set ℝ)ᶜ :=
    ((measurableSet_singleton 0).union ((measurableSet_singleton 1).union
      (measurableSet_singleton (-1)))).compl
  rw [← Measure.map_apply (measurable_randPrimeVar P) hm, randSpaceMeasure_map_randPrimeVar]
  exact randPrimeMeasure_compl_eq_zero P

/-- Almost surely, `randPrimeVar P ω ∈ {0, 1, -1}` simultaneously for all `P : MonicIrred Fq`. -/
theorem ae_forall_mem_randPrimeVar [Finite Fq] :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), ∀ P : MonicIrred Fq,
      randPrimeVar P ω ∈ ({0, 1, -1} : Set ℝ) := by
  have _ : Countable (MonicIrred Fq) := countable_monicIrred Fq
  exact ae_all_iff.mpr ae_mem_randPrimeVar

/-- Almost surely, `|randPrimeVar P ω| ≤ 1`. -/
theorem ae_abs_randPrimeVar_le_one (P : MonicIrred Fq) :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), |randPrimeVar P ω| ≤ 1 := by
  filter_upwards [ae_mem_randPrimeVar P] with ω hω
  rcases hω with h0 | h1 | hm1
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

/-- Almost surely, `|randPrimeVar P ω| ≤ 1` simultaneously for all `P : MonicIrred Fq`. -/
theorem ae_forall_abs_randPrimeVar_le_one [Finite Fq] :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), ∀ P : MonicIrred Fq, |randPrimeVar P ω| ≤ 1 := by
  filter_upwards [ae_forall_mem_randPrimeVar] with ω hω P
  rcases hω P with h0 | h1 | hm1
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

/-- Each `randPrimeVar P` lies in `ℒ^p` for all `p : ℝ≥0∞`. -/
theorem memLp_randPrimeVar (P : MonicIrred Fq) (p : ℝ≥0∞) :
    MemLp (randPrimeVar (Fq := Fq) P) p (randSpaceMeasure Fq) :=
  MemLp.of_bound (aestronglyMeasurable_randPrimeVar P) 1 (ae_abs_randPrimeVar_le_one P)

/-- Each `randPrimeVar P` is integrable against `randSpaceMeasure Fq`. -/
theorem integrable_randPrimeVar (P : MonicIrred Fq) :
    Integrable (randPrimeVar (Fq := Fq) P) (randSpaceMeasure Fq) :=
  (memLp_randPrimeVar P 1).integrable le_rfl

/-- `E[X(P)] = 0` for every monic irreducible `P`. -/
theorem integral_randPrimeVar (P : MonicIrred Fq) :
    ∫ ω, randPrimeVar P ω ∂(randSpaceMeasure Fq) = 0 := by
  have hmap := integral_map (aemeasurable_randPrimeVar P) aestronglyMeasurable_id
  rw [randSpaceMeasure_map_randPrimeVar, integral_randPrimeMeasure] at hmap
  simp only [id_eq, smul_eq_mul, mul_zero, zero_add, mul_one, mul_neg] at hmap
  linarith [hmap]

/-- `E[X(P)^k]` for any `k : ℕ`: `1` if `k = 0`, `|P| / (|P| + 1)` if `k ≥ 1` is even,
and `0` if `k` is odd. -/
theorem integral_randPrimeVar_pow (P : MonicIrred Fq) (k : ℕ) :
    ∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq) =
      if k = 0 then 1
      else if Even k then (polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1)
      else 0 := by
  have hm : AEStronglyMeasurable (fun x : ℝ => x ^ k)
      ((randSpaceMeasure Fq).map (randPrimeVar P)) := by fun_prop
  have hmap := integral_map (aemeasurable_randPrimeVar P) hm
  rw [randSpaceMeasure_map_randPrimeVar, integral_randPrimeMeasure] at hmap
  rw [← hmap]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, pow_zero, smul_eq_mul, mul_one]
    have hP : (0 : ℝ) < (polyNorm P.1 : ℝ) + 1 := by positivity
    field_simp [hP.ne']; ring
  · rw [ite_eq_right hk0, zero_pow hk0, one_pow, smul_eq_mul, mul_zero, zero_add,
      smul_eq_mul, mul_one, smul_eq_mul]
    by_cases he : Even k
    · rw [ite_eq_left he, he.neg_one_pow, mul_one]
      have hP : (0 : ℝ) < (polyNorm P.1 : ℝ) + 1 := by positivity
      field_simp [hP.ne']; ring
    · rw [ite_eq_right he, (Nat.not_even_iff_odd.mp he).neg_one_pow, mul_neg, mul_one,
        add_neg_cancel]

/-- For `k ≥ 1`, `E[X(P)^k]` is `(1 + |P|⁻¹)⁻¹` if `k` is even and `0` if `k` is odd. -/
theorem integral_randPrimeVar_pow_of_pos [Finite Fq] (P : MonicIrred Fq) {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, randPrimeVar P ω ^ k ∂(randSpaceMeasure Fq) =
      if Even k then (1 + (polyNorm P.1 : ℝ)⁻¹)⁻¹ else 0 := by
  rw [integral_randPrimeVar_pow, ite_eq_right (by omega)]
  have hP0 : (polyNorm P.1 : ℝ) ≠ 0 := by linarith [two_le_polyNorm_monicIrred_real P]
  have hP1 : (polyNorm P.1 : ℝ) + 1 ≠ 0 := by linarith [two_le_polyNorm_monicIrred_real P]
  split_ifs with he
  · field_simp [hP0, hP1]
  · rfl

/-- `E[X(P)^2] = |P| / (|P| + 1)`. -/
theorem integral_randPrimeVar_sq (P : MonicIrred Fq) :
    ∫ ω, randPrimeVar P ω ^ 2 ∂(randSpaceMeasure Fq) =
      (polyNorm P.1 : ℝ) / ((polyNorm P.1 : ℝ) + 1) := by
  simpa using integral_randPrimeVar_pow P 2

end RandomModelSpace

/-! ### 2. Multiplicative Extension and Expectation Formula -/

section MultiplicativeExtension

variable {Fq : Type*} [Field Fq]

/-- Multiplicative extension `\mathbb{X}(f)` of `randPrimeVar` to polynomials `f ∈ Fq[X]`
(zero outside monic polynomials). -/
noncomputable def randPolyVar (f : Fq[X]) (ω : RandOmega Fq) : ℝ := by
  classical
  let _ : DecidableEq Fq := Classical.decEq Fq
  exact if f.Monic then
    ((UniqueFactorizationMonoid.normalizedFactors f).map fun P =>
      if hP : P.Monic ∧ Irreducible P then randPrimeVar ⟨P, hP⟩ ω else 1).prod
  else 0

theorem normalizedFactors_eq_of_decidableEq [inst : DecidableEq Fq] (f : Fq[X]) :
    @UniqueFactorizationMonoid.normalizedFactors Fq[X] _
      (@Polynomial.instNormalizationMonoid Fq _ _
        (@CommGroupWithZero.instStrongNormalizedGCDMonoid Fq _
          (Classical.decEq Fq)).toNormalizationMonoid)
      Polynomial.uniqueFactorizationMonoid f =
      UniqueFactorizationMonoid.normalizedFactors f := by
  cases Subsingleton.elim (Classical.decEq Fq) inst
  rfl

/-- Definitional unfolding of `randPolyVar` when `[DecidableEq Fq]` is available. -/
theorem randPolyVar_def [DecidableEq Fq] (f : Fq[X]) (ω : RandOmega Fq) :
    randPolyVar f ω = @ite _ f.Monic (Classical.propDecidable _)
      (((UniqueFactorizationMonoid.normalizedFactors f).map fun P =>
        @dite _ (P.Monic ∧ Irreducible P) (Classical.propDecidable _)
          (fun hP => randPrimeVar ⟨P, hP⟩ ω) (fun _ => 1)).prod)
      0 := by
  unfold randPolyVar
  dsimp only
  rw [normalizedFactors_eq_of_decidableEq]
  congr 1
  congr 1
  congr 1
  funext P
  by_cases hP : P.Monic ∧ Irreducible P
  · simp [hP]
  · simp [hP]

/-- Outside monic polynomials, `randPolyVar` evaluates to `0`. -/
theorem randPolyVar_of_not_monic {f : Fq[X]} (hf : ¬ f.Monic) (ω : RandOmega Fq) :
    randPolyVar f ω = 0 := by
  classical
  rw [randPolyVar_def, ite_eq_right hf]

/-- At `1`, `randPolyVar 1 ω = 1`. -/
@[simp, grind =]
theorem randPolyVar_one (ω : RandOmega Fq) : randPolyVar (1 : Fq[X]) ω = 1 := by
  classical
  rw [randPolyVar_def, ite_eq_left monic_one, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.map_zero, Multiset.prod_zero]

/-- At a monic irreducible `P : MonicIrred Fq`, `randPolyVar P.1 ω = randPrimeVar P ω`. -/
@[simp, grind =]
theorem randPolyVar_monicIrred (P : MonicIrred Fq) (ω : RandOmega Fq) :
    randPolyVar P.1 ω = randPrimeVar P ω := by
  classical
  rw [randPolyVar_def, ite_eq_left P.2.1,
    UniqueFactorizationMonoid.normalizedFactors_irreducible P.2.2, P.2.1.normalize_eq_self,
    Multiset.map_singleton, Multiset.prod_singleton, dite_eq_left P.2]

theorem mem_normalizedFactors_monic_irred [DecidableEq Fq] {f P : Fq[X]}
    (hP : P ∈ UniqueFactorizationMonoid.normalizedFactors f) :
    P.Monic ∧ Irreducible P := by
  exact ⟨(normalize_eq_self_iff_monic
      (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hP)).mp
      (UniqueFactorizationMonoid.normalize_normalized_factor P hP),
    UniqueFactorizationMonoid.irreducible_of_normalized_factor P hP⟩

/-- Prime-power product formula for `randPolyVar f ω` when `f` is monic. -/
theorem randPolyVar_eq_prod_normalizedFactors [DecidableEq Fq] {f : Fq[X]} (hf : f.Monic)
    (ω : RandOmega Fq) :
    randPolyVar f ω =
      ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        (@dite _ (P.Monic ∧ Irreducible P) (Classical.propDecidable _)
          (fun hP => randPrimeVar ⟨P, hP⟩ ω) (fun _ => 1)) ^
          ((UniqueFactorizationMonoid.normalizedFactors f).count P) := by
  classical
  rw [randPolyVar_def, ite_eq_left hf, ← Finset.prod_multiset_map_count]

/-- Complete multiplicativity of `randPolyVar` on monic polynomials. -/
theorem randPolyVar_mul {f g : Fq[X]} (hf : f.Monic) (hg : g.Monic) (ω : RandOmega Fq) :
    randPolyVar (f * g) ω = randPolyVar f ω * randPolyVar g ω := by
  classical
  rw [randPolyVar_def, ite_eq_left (hf.mul hg), randPolyVar_def, ite_eq_left hf,
    randPolyVar_def, ite_eq_left hg,
    UniqueFactorizationMonoid.normalizedFactors_mul hf.ne_zero hg.ne_zero,
    Multiset.map_add, Multiset.prod_add]

/-- Power compatibility of `randPolyVar` on monic polynomials. -/
theorem randPolyVar_pow {f : Fq[X]} (hf : f.Monic) (n : ℕ) (ω : RandOmega Fq) :
    randPolyVar (f ^ n) ω = randPolyVar f ω ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, randPolyVar_mul (hf.pow n) hf, ih, pow_succ]

/-- For every `f : Fq[X]`, `randPolyVar f` is measurable. -/
theorem measurable_randPolyVar (f : Fq[X]) : Measurable (randPolyVar (Fq := Fq) f) := by
  classical
  change Measurable (fun ω => randPolyVar f ω)
  by_cases hf : f.Monic
  · simp_rw [randPolyVar_eq_prod_normalizedFactors hf]
    refine Finset.measurable_prod _ fun P _ => Measurable.pow_const ?_ _
    by_cases hP : P.Monic ∧ Irreducible P
    · simp_rw [dite_eq_left hP]; exact measurable_randPrimeVar ⟨P, hP⟩
    · simp_rw [dite_eq_right hP]; exact measurable_const
  · simp_rw [randPolyVar_of_not_monic hf]; exact measurable_const

theorem isSquare_iff_forall_even_count_normalizedFactors [DecidableEq Fq]
    {f : Fq[X]} (hf : f.Monic) :
    IsSquare f ↔
      ∀ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        Even ((UniqueFactorizationMonoid.normalizedFactors f).count P) := by
  set M := UniqueFactorizationMonoid.normalizedFactors f
  constructor
  · rintro ⟨g, hg⟩ P _
    have hg0 : g ≠ 0 := by
      intro hg0
      have : f = 0 := by rw [hg, hg0, mul_zero]
      exact hf.ne_zero this
    have hMeq : M = UniqueFactorizationMonoid.normalizedFactors (g * g) := by
      dsimp only [M]; rw [← hg]
    rw [hMeq, UniqueFactorizationMonoid.normalizedFactors_mul hg0 hg0]
    exact ⟨(UniqueFactorizationMonoid.normalizedFactors g).count P, by simp⟩
  · intro heven
    let A : Fq[X] := ∏ P ∈ M.toFinset, P ^ (M.count P / 2)
    have hP_mon : ∀ P ∈ M.toFinset, P.Monic := fun P hP =>
      (mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hP)).1
    have hAm : A.Monic := monic_prod_of_monic _ _ fun P hP => (hP_mon P hP).pow _
    have hA_sq : A * A = f := by
      have hpow : A * A = ∏ P ∈ M.toFinset, P ^ (M.count P) := by
        rw [← pow_two]
        dsimp only [A]
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun P hP => ?_
        rw [← pow_mul]
        obtain ⟨k, hk⟩ := heven P hP
        congr 1; omega
      have hassoc : Associated (A * A) f := by
        rw [hpow, ← Finset.prod_multiset_count M]
        exact UniqueFactorizationMonoid.prod_normalizedFactors hf.ne_zero
      exact eq_of_monic_of_associated (hAm.mul hAm) hf hassoc
    exact ⟨A, hA_sq.symm⟩

section Expf

variable [Finite Fq]

/-- Almost surely, `|randPolyVar f ω| ≤ 1` for every `f : Fq[X]`. -/
theorem ae_abs_randPolyVar_le_one (f : Fq[X]) :
    ∀ᵐ ω ∂(randSpaceMeasure Fq), |randPolyVar f ω| ≤ 1 := by
  classical
  by_cases hf : f.Monic
  · filter_upwards [ae_forall_abs_randPrimeVar_le_one] with ω hω
    rw [randPolyVar_eq_prod_normalizedFactors hf, Finset.abs_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun _ _ => abs_nonneg _)
      fun P _ => ?_).trans_eq (by simp)
    rw [abs_pow]
    refine pow_le_one₀ (abs_nonneg _) ?_
    split_ifs with hP
    · exact hω ⟨P, hP⟩
    · simp
  · filter_upwards with ω
    simp [randPolyVar_of_not_monic hf]

/-- For every `f : Fq[X]` and `p : ℝ≥0∞`, `randPolyVar f ∈ ℒ^p(randSpaceMeasure Fq)`. -/
theorem memLp_randPolyVar (f : Fq[X]) (p : ℝ≥0∞) :
    MemLp (randPolyVar (Fq := Fq) f) p (randSpaceMeasure Fq) :=
  MemLp.of_bound (measurable_randPolyVar f).aestronglyMeasurable 1 (ae_abs_randPolyVar_le_one f)

/-- For every `f : Fq[X]`, `randPolyVar f` is integrable under `randSpaceMeasure Fq`. -/
theorem integrable_randPolyVar (f : Fq[X]) :
    Integrable (randPolyVar (Fq := Fq) f) (randSpaceMeasure Fq) :=
  (memLp_randPolyVar f 1).integrable le_rfl

/-- **Expectation of `\mathbb{X}(f)` (`expf`)**: for every monic `f : Fq[X]`,
`E[\mathbb{X}(f)]` is `∏ P ∈ (normalizedFactors f).toFinset, (1 + |P|⁻¹)⁻¹` if `f` is a square
and `0` otherwise. -/
theorem integral_randPolyVar [DecidableEq Fq] {f : Fq[X]} [Decidable (IsSquare f)]
    (hf : f.Monic) :
    ∫ ω, randPolyVar f ω ∂(randSpaceMeasure Fq) =
      if IsSquare f then
        ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
          (1 + (polyNorm P : ℝ)⁻¹)⁻¹
      else 0 := by
  classical
  set M := UniqueFactorizationMonoid.normalizedFactors f
  let S : Finset (MonicIrred Fq) := M.toFinset.subtype (fun P : Fq[X] => P.Monic ∧ Irreducible P)
  have hS_mem : ∀ P : MonicIrred Fq, P ∈ S ↔ P.1 ∈ M.toFinset := fun P => Finset.mem_subtype
  have hS_eq : ∀ ω : RandOmega Fq,
      randPolyVar f ω = ∏ P : S, randPrimeVar P.1 ω ^ (M.count P.1.1) := fun ω => by
    rw [randPolyVar_eq_prod_normalizedFactors hf]
    have hbij : ∏ P ∈ M.toFinset,
          (@dite _ (P.Monic ∧ Irreducible P) (Classical.propDecidable _)
            (fun hP => randPrimeVar ⟨P, hP⟩ ω) (fun _ => 1)) ^ (M.count P) =
        ∏ P ∈ S, randPrimeVar P ω ^ (M.count P.1) := by
      symm
      refine Finset.prod_bij (fun P _ => P.1)
        (fun P hP => (hS_mem P).mp hP)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun Q hQ => ⟨⟨Q, mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hQ)⟩,
          (hS_mem _).mpr hQ, rfl⟩)
        (fun P hP => by
          have hP' := mem_normalizedFactors_monic_irred
            (Multiset.mem_toFinset.mp ((hS_mem P).mp hP))
          rw [dite_eq_left hP'])
    exact hbij.trans (Finset.prod_coe_sort S (fun P => randPrimeVar P ω ^ (M.count P.1))).symm
  simp_rw [hS_eq]
  have hind : iIndepFun (fun P : S => fun ω : RandOmega Fq => randPrimeVar P.1 ω ^ (M.count P.1.1))
      (randSpaceMeasure Fq) :=
    (iIndepFun_randPrimeVar.precomp Subtype.val_injective).comp
      (fun P x => x ^ (M.count P.1.1)) (fun _ => by fun_prop)
  have hmeas : ∀ P : S, AEStronglyMeasurable
      (fun ω : RandOmega Fq => randPrimeVar P.1 ω ^ (M.count P.1.1)) (randSpaceMeasure Fq) :=
    fun P => ((measurable_randPrimeVar P.1).pow_const _).aestronglyMeasurable
  rw [hind.integral_fun_prod_eq_prod_integral hmeas]
  have hfactor : ∀ P : S,
      (∫ ω, randPrimeVar P.1 ω ^ (M.count P.1.1) ∂(randSpaceMeasure Fq)) =
        if Even (M.count P.1.1) then (1 + (polyNorm P.1.1 : ℝ)⁻¹)⁻¹ else 0 := fun P =>
    integral_randPrimeVar_pow_of_pos P.1
      (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ((hS_mem P.1).mp P.2)))
  simp_rw [hfactor]
  by_cases hsq : IsSquare f
  · rw [ite_eq_left hsq]
    have hev := (isSquare_iff_forall_even_count_normalizedFactors hf).mp hsq
    have hprod_eq : ∀ P : S,
        (if Even (M.count P.1.1) then (1 + (polyNorm P.1.1 : ℝ)⁻¹)⁻¹ else 0) =
          (1 + (polyNorm P.1.1 : ℝ)⁻¹)⁻¹ := fun P =>
      ite_eq_left (hev P.1.1 ((hS_mem P.1).mp P.2))
    have hprod_fun :
        (∏ P : S, if Even (M.count P.1.1) then (1 + (polyNorm P.1.1 : ℝ)⁻¹)⁻¹ else 0) =
          ∏ P : S, (1 + (polyNorm P.1.1 : ℝ)⁻¹)⁻¹ :=
      Finset.prod_congr rfl fun P _ => hprod_eq P
    rw [hprod_fun, Finset.prod_coe_sort S (fun P => (1 + (polyNorm P.1 : ℝ)⁻¹)⁻¹)]
    refine Finset.prod_bij (fun P _ => P.1)
      (fun P hP => (hS_mem P).mp hP)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun Q hQ => ⟨⟨Q, mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hQ)⟩,
        (hS_mem _).mpr hQ, rfl⟩)
      (fun _ _ => rfl)
  · rw [ite_eq_right hsq]
    have hnot := (isSquare_iff_forall_even_count_normalizedFactors hf).not.mp hsq
    push Not at hnot
    obtain ⟨Q, hQ, hodd⟩ := hnot
    let Q' : S := ⟨⟨Q, mem_normalizedFactors_monic_irred (Multiset.mem_toFinset.mp hQ)⟩,
      (hS_mem _).mpr hQ⟩
    exact Finset.prod_eq_zero (Finset.mem_univ Q') (ite_eq_right (by simpa [Q'] using hodd))

/-- When `f` is monic and not a square, `E[\mathbb{X}(f)] = 0`. -/
theorem integral_randPolyVar_of_not_isSquare {f : Fq[X]} (hf : f.Monic) (hsq : ¬ IsSquare f) :
    ∫ ω, randPolyVar f ω ∂(randSpaceMeasure Fq) = 0 := by
  classical
  rw [integral_randPolyVar hf, ite_eq_right hsq]

/-- For any monic `f : Fq[X]`,
`E[\mathbb{X}(f^2)] = ∏ P ∈ (normalizedFactors f).toFinset, (1 + |P|⁻¹)⁻¹`. -/
theorem integral_randPolyVar_sq [DecidableEq Fq] {f : Fq[X]} (hf : f.Monic) :
    ∫ ω, randPolyVar (f ^ 2) ω ∂(randSpaceMeasure Fq) =
      ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        (1 + (polyNorm P : ℝ)⁻¹)⁻¹ := by
  classical
  rw [integral_randPolyVar (hf.pow 2), ite_eq_left ⟨f, sq f⟩]
  have hset : (UniqueFactorizationMonoid.normalizedFactors (f ^ 2)).toFinset =
      (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
    ext P
    simp [UniqueFactorizationMonoid.normalizedFactors_pow]
  rw [hset]

end Expf

end MultiplicativeExtension

end Papers.arxiv_1804_09847
