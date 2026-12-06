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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_1801_03055.Nussinov
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Probabilistic Reconstruction Failure for Random Structure Pairs

Formalizes the i.i.d. Bernoulli(`q`) random nucleotide-pairing model, exact binomial and
pair-difference probabilities, binomial concentration and symmetry bounds, and the asymptotic
high-probability reconstruction failure theorem (Theorem 1) from Section 4 of Torin Greenwood and
Christine E. Heitsch, *Deconvolving RNA base pairing signals* (`arXiv:1801.03055v2`).

## Main declarations

- `bernoulliBoolMeasure`, `isProbabilityMeasure_bernoulliBoolMeasure`: single-nucleotide
  Bernoulli(`q`) probability measure on `Bool` (`true` with probability `q`, `false` with
  probability `1 - q`).
- `randomStructurePairMeasure`, `isProbabilityMeasure_randomStructurePairMeasure`: joint i.i.d.
  probability measure on `PairingProfile n × PairingProfile n` induced by independent
  `bernoulliBoolMeasure q` nucleotides.
- `prob_pairedSymmDiffCount_and_pairedDiffCount`, `prob_pairedSymmDiffCount_eq`: exact binomial
  probabilities for `[\#bp](A \Delta B) = k` and `[\#bp](A - B) = j` (Eqs. (4), (5), and line
  325).
- `njCase1Threshold_nonneg`, `njCase1Threshold_pos`: sign bounds for the Case 1 threshold
  `(1 / 2 - C / 4) * (n - i)`.
- `binomial_lower_tail_le`, `binomial_half_floor_tail_ge`: Chebyshev lower-tail concentration for
  `Binomial(n, r)` and central floor-tail lower bound for `Binomial(k, 1 / 2)`.
- `twoModePredictedRatio_symm`, `twoClassTVD_twoModePredictedRatio_symm`: symmetry of the
  two-mode predicted ratio and two-class TVD under `(A, B, p) ↔ (B, A, 1 - p)`.
- `njCutoff`, `probabilisticLimit_case1`, `probabilisticLimit_case2`,
  `tendsto_prob_exists_high_tvd`: regime cutoff `C_n^* = RT \log 9 / (0.3 C_q n)`, high-probability
  TVD lower bounds in the small-`C` and large-`C` regimes, and the main limit theorem
  `lim_{n → ∞} P_n = 1` (Theorem 1).

## Source correspondence

- `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`), Section 4:
  - Random structure pair model (lines 163, 257–260): `bernoulliBoolMeasure`,
    `randomStructurePairMeasure`.
  - Exact pair-difference probabilities (Eqs. (4), (5), line 325):
    `prob_pairedSymmDiffCount_and_pairedDiffCount`, `prob_pairedSymmDiffCount_eq`.
  - Case 1 (`C ≤ C_n^*`, lines 245–296, Eq. (6)): `njCase1Threshold_nonneg`,
    `njCase1Threshold_pos`, `binomial_half_floor_tail_ge`, `twoModePredictedRatio_symm`,
    `probabilisticLimit_case1`.
  - Case 2 (`C ≥ C_n^*`, lines 306–341): `binomial_lower_tail_le`, `probabilisticLimit_case2`.
  - Theorem 1 (lines 169–170): `njCutoff`, `tendsto_prob_exists_high_tvd`.

## Formalization notes

- In `DeconvolvingRNA.tex` (`arXiv:1801.03055v2`, line 253), the proof of Theorem 1 states that
  for `0 ≤ i ≤ n`, the right-hand side `(1 / 2 - C / 4)(n - i)` of the Case 1 inequality is
  "nonpositive and nonincreasing in `C`"; for `0 < C < 2` (in particular for `C ≤ C_n^*` when `n`
  is sufficiently large), `(1 / 2 - C / 4)(n - i)` is nonnegative (and strictly positive for
  `i < n`), while indeed nonincreasing in `C` (`njCase1Threshold_nonneg`, `njCase1Threshold_pos`).
-/

public section

namespace Papers.arxiv_1801_03055

/-! ### Random i.i.d. Bernoulli(`q`) Structure Pair Model -/

/-- Single-nucleotide Bernoulli(`q`) measure on `Bool`, assigning weight `q` to `true` (paired)
and `1 - q` to `false` (unpaired). -/
noncomputable def bernoulliBoolMeasure (q : ℝ) : MeasureTheory.Measure Bool :=
  ENNReal.ofReal q • MeasureTheory.Measure.dirac true +
    ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac false

/-- Unfolding lemma for `bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (q : ℝ) :
    bernoulliBoolMeasure q =
      ENNReal.ofReal q • MeasureTheory.Measure.dirac true +
        ENNReal.ofReal (1 - q) • MeasureTheory.Measure.dirac false := by
  unfold bernoulliBoolMeasure; rfl

/-- For `q ∈ [0, 1]`, `bernoulliBoolMeasure q` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (bernoulliBoolMeasure q) where
  measure_univ := by
    rw [bernoulliBoolMeasure_def]
    simp only [add_apply, smul_apply, MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2)]; norm_num

/-- Real-valued probability of `true` under `bernoulliBoolMeasure q` for `q ∈ [0, 1]`. -/
theorem bernoulliBoolMeasure_real_singleton_true {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure q).real {true} = q := by
  rw [bernoulliBoolMeasure_def]; simp [MeasureTheory.Measure.real, ENNReal.toReal_ofReal hq.1]

/-- Real-valued probability of `false` under `bernoulliBoolMeasure q` for `q ∈ [0, 1]`. -/
theorem bernoulliBoolMeasure_real_singleton_false {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliBoolMeasure q).real {false} = 1 - q := by
  rw [bernoulliBoolMeasure_def]
  simp [MeasureTheory.Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2)]

/-- Joint i.i.d. Bernoulli(`q`) probability measure on pairs of binary pairing profiles of length
`n` (Section 4, lines 163 and 257–260). -/
noncomputable def randomStructurePairMeasure (q : ℝ) (n : ℕ) :
    MeasureTheory.Measure (PairingProfile n × PairingProfile n) :=
  (MeasureTheory.Measure.pi fun _ : Fin n ↦
      (bernoulliBoolMeasure q).prod (bernoulliBoolMeasure q)).map
    fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)

/-- Unfolding lemma for `randomStructurePairMeasure`. -/
theorem randomStructurePairMeasure_def (q : ℝ) (n : ℕ) :
    randomStructurePairMeasure q n =
      (MeasureTheory.Measure.pi fun _ : Fin n ↦
          (bernoulliBoolMeasure q).prod (bernoulliBoolMeasure q)).map
        fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2) := by
  unfold randomStructurePairMeasure; rfl

/-- For `q ∈ [0, 1]`, `randomStructurePairMeasure q n` is a probability measure. -/
theorem isProbabilityMeasure_randomStructurePairMeasure {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : MeasureTheory.IsProbabilityMeasure (randomStructurePairMeasure q n) where
  measure_univ := by
    have := isProbabilityMeasure_bernoulliBoolMeasure hq
    rw [randomStructurePairMeasure_def,
      MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.univ]; simp

private def pairOfSeqEquiv (n : ℕ) :
    (Fin n → Bool × Bool) ≃ PairingProfile n × PairingProfile n where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun AB i := (AB.1 i, AB.2 i)
  left_inv _ := by ext i <;> rfl
  right_inv AB := by rcases AB with ⟨A, B⟩; rfl

private def sitePairWeight (q : ℝ) : Bool × Bool → ℝ
  | (true, true) => q ^ 2
  | (false, false) => (1 - q) ^ 2
  | (true, false) => q * (1 - q)
  | (false, true) => q * (1 - q)

private lemma siteProdMeasure_real_singleton {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool × Bool) :
    ((bernoulliBoolMeasure q).prod (bernoulliBoolMeasure q)).real {b} = sitePairWeight q b := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hq
  have hsing : ({b} : Set (Bool × Bool)) = {b.1} ×ˢ {b.2} := by ext x; simp [Prod.ext_iff]
  rw [MeasureTheory.Measure.real, hsing, MeasureTheory.Measure.prod_prod, ENNReal.toReal_mul,
    ← MeasureTheory.Measure.real, ← MeasureTheory.Measure.real]
  rcases b with ⟨_ | _, _ | _⟩ <;> simp [bernoulliBoolMeasure_real_singleton_false hq,
    bernoulliBoolMeasure_real_singleton_true hq, sitePairWeight] <;> ring

/-- Real-valued probability of an individual pairing-profile pair `(A, B)` under
`randomStructurePairMeasure q n`. -/
theorem randomStructurePairMeasure_real_singleton {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (AB : PairingProfile n × PairingProfile n) :
    (randomStructurePairMeasure q n).real {AB} =
      ∏ i : Fin n,
        ((bernoulliBoolMeasure q).prod (bernoulliBoolMeasure q)).real {(AB.1 i, AB.2 i)} := by
  have := isProbabilityMeasure_bernoulliBoolMeasure hq
  let g : Fin n → Bool × Bool := (pairOfSeqEquiv n).symm AB
  have hpre :
      (fun f : Fin n → Bool × Bool ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) ⁻¹' {AB} = {g} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_singleton_iff, g, pairOfSeqEquiv, Equiv.coe_fn_symm_mk]
    exact ⟨fun h ↦ funext fun i ↦ Prod.ext (congrFun (congrArg Prod.fst h) i)
      (congrFun (congrArg Prod.snd h) i), fun h ↦ h ▸ rfl⟩
  rw [randomStructurePairMeasure_def, MeasureTheory.Measure.real,
    MeasureTheory.Measure.map_apply Measurable.of_discrete (measurableSet_singleton AB),
    hpre, MeasureTheory.Measure.pi_singleton, ENNReal.toReal_prod]; rfl

private lemma randomStructurePairMeasure_real_set {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (E : Set (PairingProfile n × PairingProfile n)) :
    (randomStructurePairMeasure q n).real E =
      ∑ AB : PairingProfile n × PairingProfile n,
        E.indicator (fun AB ↦ ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i)) AB := by
  classical
  have := isProbabilityMeasure_randomStructurePairMeasure hq n
  let s : Finset (PairingProfile n × PairingProfile n) := Finset.univ.filter (· ∈ E)
  have hE : (⋃ AB ∈ s, ({AB} : Set (PairingProfile n × PairingProfile n))) = E := by ext x; simp [s]
  have hdisj : (s : Set (PairingProfile n × PairingProfile n)).PairwiseDisjoint
      (fun AB ↦ ({AB} : Set (PairingProfile n × PairingProfile n))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  conv_lhs => rw [← hE]
  rw [MeasureTheory.measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun AB _ ↦ ?_
  by_cases hAB : AB ∈ E
  · simp only [hAB, ↓reduceIte, Set.indicator_of_mem, randomStructurePairMeasure_real_singleton hq]
    exact Finset.prod_congr rfl fun i _ ↦ siteProdMeasure_real_singleton hq (AB.1 i, AB.2 i)
  · simp [hAB]

/-- Swapping `(A, B) ↦ (B, A)` preserves `randomStructurePairMeasure q n`. -/
theorem randomStructurePairMeasure_swap_real {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) (E : Set (PairingProfile n × PairingProfile n)) :
    (randomStructurePairMeasure q n).real (Prod.swap ⁻¹' E) =
      (randomStructurePairMeasure q n).real E := by
  classical
  rw [randomStructurePairMeasure_real_set hq, randomStructurePairMeasure_real_set hq]
  refine Fintype.sum_equiv (Equiv.prodComm (PairingProfile n) (PairingProfile n)) _ _ fun AB ↦ ?_
  simp only [Equiv.prodComm_apply, Set.indicator_apply, Set.mem_preimage]
  by_cases hAB : Prod.swap AB ∈ E
  · simp only [hAB, ↓reduceIte]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rcases AB with ⟨A, B⟩; dsimp [sitePairWeight]; cases A i <;> cases B i <;> rfl
  · simp [hAB]

/-! ### Exact Combinatorial and Binomial Probability Identities -/

private lemma pairedDiffCount_cons {n : ℕ} (a b : Bool) (A B : PairingProfile n) :
    pairedDiffCount (Fin.cons a A) (Fin.cons b B) =
      (if a = true ∧ b = false then 1 else 0) + pairedDiffCount A B := by
  rw [pairedDiffCount_def, pairedDiffCount_def, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ]

private lemma pairedSymmDiffCount_cons {n : ℕ} (a b : Bool) (A B : PairingProfile n) :
    pairedSymmDiffCount (Fin.cons a A) (Fin.cons b B) =
      (if a ≠ b then 1 else 0) + pairedSymmDiffCount A B := by
  rw [pairedSymmDiffCount_def, pairedSymmDiffCount_def,
    pairedDiffCount_cons a b A B, pairedDiffCount_cons b a B A]
  cases a <;> cases b <;> simp <;> ring

private def weightedJointCount (q : ℝ) (n k j : ℕ) : ℝ :=
  ∑ AB : PairingProfile n × PairingProfile n,
    if pairedSymmDiffCount AB.1 AB.2 = k ∧ pairedDiffCount AB.1 AB.2 = j then
      ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i) else 0

private lemma weightedJointCount_siteSplit (q : ℝ) (n k j : ℕ) (a b : Bool) (dk dj : ℕ) (w : ℝ)
    (hdk : (if a ≠ b then 1 else 0) = dk) (hdj : (if a = true ∧ b = false then 1 else 0) = dj)
    (hw : sitePairWeight q (a, b) = w) :
    (∑ A : PairingProfile n, ∑ B : PairingProfile n,
      if pairedSymmDiffCount (Fin.cons a A) (Fin.cons b B) = k ∧
          pairedDiffCount (Fin.cons a A) (Fin.cons b B) = j then
        ∏ i : Fin (n + 1), sitePairWeight q ((Fin.cons a A : PairingProfile (n + 1)) i,
          (Fin.cons b B : PairingProfile (n + 1)) i) else 0) =
    if dk ≤ k ∧ dj ≤ j then w * weightedJointCount q n (k - dk) (j - dj) else 0 := by
  simp only [pairedSymmDiffCount_cons, pairedDiffCount_cons, hdk, hdj,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, hw]
  simp_rw [show ∀ A B : PairingProfile n,
    (dk + pairedSymmDiffCount A B = k ∧ dj + pairedDiffCount A B = j) ↔
    (dk ≤ k ∧ dj ≤ j ∧ pairedSymmDiffCount A B = k - dk ∧ pairedDiffCount A B = j - dj) from
    fun _ _ ↦ by omega]
  rw [← Fintype.sum_prod_type (f := fun AB : PairingProfile n × PairingProfile n ↦
    if dk ≤ k ∧ dj ≤ j ∧ pairedSymmDiffCount AB.1 AB.2 = k - dk ∧
        pairedDiffCount AB.1 AB.2 = j - dj then
      w * ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i) else 0)]
  by_cases hk : dk ≤ k <;> by_cases hj : dj ≤ j <;>
    simp [weightedJointCount, Finset.mul_sum, hk, hj]

private lemma weightedJointCount_succ (q : ℝ) (n k j : ℕ) :
    weightedJointCount q (n + 1) k j =
      (if 1 ≤ k ∧ 1 ≤ j then q * (1 - q) * weightedJointCount q n (k - 1) (j - 1) else 0) +
      (if 1 ≤ k then q * (1 - q) * weightedJointCount q n (k - 1) j else 0) +
      (q ^ 2 + (1 - q) ^ 2) * weightedJointCount q n k j := by
  let e : (Bool × PairingProfile n) × (Bool × PairingProfile n) ≃
      PairingProfile (n + 1) × PairingProfile (n + 1) :=
    Equiv.prodCongr (Fin.consEquiv fun _ ↦ Bool) (Fin.consEquiv fun _ ↦ Bool)
  conv_lhs => unfold weightedJointCount
  rw [← Equiv.sum_comp e]
  simp only [e, Equiv.prodCongr_apply, Prod.map_apply, Fin.consEquiv_apply, Fintype.sum_prod_type]
  rw [Fintype.sum_bool]; simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
  rw [weightedJointCount_siteSplit q n k j true true 0 0 (q ^ 2) rfl rfl rfl,
    weightedJointCount_siteSplit q n k j true false 1 1 (q * (1 - q)) rfl rfl rfl,
    weightedJointCount_siteSplit q n k j false true 1 0 (q * (1 - q)) rfl rfl rfl,
    weightedJointCount_siteSplit q n k j false false 0 0 ((1 - q) ^ 2) rfl rfl rfl]
  simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, and_true]; ring

private lemma weightedJointCount_eq (q : ℝ) (n k j : ℕ) :
    weightedJointCount q n k j =
      if k ≤ n ∧ j ≤ k then
        (n.choose k : ℝ) * (k.choose j : ℝ) * (q * (1 - q)) ^ k *
          (q ^ 2 + (1 - q) ^ 2) ^ (n - k)
      else 0 := by
  induction n generalizing k j with
  | zero =>
    unfold weightedJointCount
    have h0 : ∀ AB : PairingProfile 0 × PairingProfile 0,
        pairedSymmDiffCount AB.1 AB.2 = 0 ∧ pairedDiffCount AB.1 AB.2 = 0 := fun AB ↦ by
      rw [pairedSymmDiffCount_def, pairedDiffCount_def, pairedDiffCount_def]; simp
    simp only [h0, Finset.univ_eq_empty, Finset.prod_empty, nonpos_iff_eq_zero]
    rcases k with _ | k <;> rcases j with _ | j <;> simp
  | succ n ih =>
    rw [weightedJointCount_succ, ih, ih, ih]
    rcases k with _ | k
    · rcases j with _ | j
      · simp [pow_succ']
      · simp
    · have hchN : ((n + 1).choose (k + 1) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ n k
      rcases j with _ | j
      · by_cases hkn : k + 1 ≤ n
        · have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
          have h2 : n - k = (n - (k + 1)) + 1 := by omega
          simp [show k ≤ n by omega, hkn, hchN, h1, h2, pow_succ']; ring
        · by_cases hkeq : k = n
          · subst hkeq; simp [Nat.choose_self, pow_succ']
          · simp [show ¬ k ≤ n by omega, hkn]
      · have hchK : ((k + 1).choose (j + 1) : ℝ) = (k.choose j : ℝ) + (k.choose (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_succ_succ k j
        by_cases hkn : k + 1 ≤ n
        · have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
          have h2 : n - k = (n - (k + 1)) + 1 := by omega
          by_cases hjk : j < k
          · simp [show k ≤ n by omega, hkn, show j ≤ k by omega, show j + 1 ≤ k by omega,
              show j + 1 ≤ k + 1 by omega, hchN, hchK, h1, h2, pow_succ']; ring
          · by_cases hjeq : j = k
            · subst hjeq; simp [show j ≤ n by omega, hkn, hchN, h1, h2, pow_succ']; ring
            · simp [show ¬ j ≤ k by omega, show ¬ j + 1 ≤ k by omega, show ¬ j + 1 ≤ k + 1 by omega]
        · by_cases hkeq : k = n
          · subst hkeq; by_cases hjk : j < k
            · simp [show j ≤ k by omega, show j + 1 ≤ k by omega, show j + 1 ≤ k + 1 by omega,
                Nat.choose_self, hchK, pow_succ']; ring
            · by_cases hjeq : j = k
              · subst hjeq; simp [Nat.choose_self, pow_succ']
              · simp [show ¬ j ≤ k by omega, show ¬ j + 1 ≤ k by omega,
                  show ¬ j + 1 ≤ k + 1 by omega]
          · simp [show ¬ k ≤ n by omega, hkn]

/-- Exact joint probability of `[\#bp](A \Delta B) = k` and `[\#bp](A - B) = j` under the i.i.d.
Bernoulli(`q`) model (Section 4, Eqs. (4) and (5)). -/
theorem prob_pairedSymmDiffCount_and_pairedDiffCount {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {n k j : ℕ} (hk : k ≤ n) (hj : j ≤ k) :
    (randomStructurePairMeasure q n).real
      {AB : PairingProfile n × PairingProfile n |
        pairedSymmDiffCount AB.1 AB.2 = k ∧ pairedDiffCount AB.1 AB.2 = j} =
      (n.choose k : ℝ) * (k.choose j : ℝ) * (q * (1 - q)) ^ k *
        (q ^ 2 + (1 - q) ^ 2) ^ (n - k) := by
  classical
  rw [randomStructurePairMeasure_real_set hq]
  have heq : (∑ AB : PairingProfile n × PairingProfile n,
      {AB : PairingProfile n × PairingProfile n |
        pairedSymmDiffCount AB.1 AB.2 = k ∧ pairedDiffCount AB.1 AB.2 = j}.indicator
        (fun AB ↦ ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i)) AB) =
      weightedJointCount q n k j :=
    Finset.sum_congr rfl fun AB _ ↦ by simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq, weightedJointCount_eq]; simp [hk, hj]

/-- Exact binomial probability of `[\#bp](A \Delta B) = k` under the i.i.d. Bernoulli(`q`) model
(Section 4, line 325). -/
theorem prob_pairedSymmDiffCount_eq {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {n k : ℕ} (hk : k ≤ n) :
    (randomStructurePairMeasure q n).real
      {AB : PairingProfile n × PairingProfile n | pairedSymmDiffCount AB.1 AB.2 = k} =
      (n.choose k : ℝ) * (2 * q * (1 - q)) ^ k * (q ^ 2 + (1 - q) ^ 2) ^ (n - k) := by
  classical
  have hbinom : (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) = (2 : ℝ) ^ k := by
    have h := add_pow (1 : ℝ) (1 : ℝ) k; norm_num at h; simpa [mul_comm] using h.symm
  rw [randomStructurePairMeasure_real_set hq]
  have hpart : ∀ AB : PairingProfile n × PairingProfile n,
      {AB : PairingProfile n × PairingProfile n | pairedSymmDiffCount AB.1 AB.2 = k}.indicator
        (fun AB ↦ ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i)) AB =
      ∑ j ∈ Finset.range (k + 1),
        if pairedSymmDiffCount AB.1 AB.2 = k ∧ pairedDiffCount AB.1 AB.2 = j then
          ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i) else 0 := by
    intro AB; simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases hAB : pairedSymmDiffCount AB.1 AB.2 = k
    · simp [hAB, Finset.mem_range.mpr (Nat.lt_succ_of_le
        (hAB ▸ pairedDiffCount_le_pairedSymmDiffCount AB.1 AB.2))]
    · simp [hAB]
  simp_rw [hpart]; rw [Finset.sum_comm]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      (∑ AB : PairingProfile n × PairingProfile n,
        if pairedSymmDiffCount AB.1 AB.2 = k ∧ pairedDiffCount AB.1 AB.2 = j then
          ∏ i : Fin n, sitePairWeight q (AB.1 i, AB.2 i) else 0) =
      (n.choose k : ℝ) * (k.choose j : ℝ) * (q * (1 - q)) ^ k *
        (q ^ 2 + (1 - q) ^ 2) ^ (n - k) := fun j hj ↦ by
    change weightedJointCount q n k j = _
    rw [weightedJointCount_eq]; simp [hk, Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
  rw [Finset.sum_congr rfl hterm]
  have hsum : (∑ j ∈ Finset.range (k + 1),
      (n.choose k : ℝ) * (k.choose j : ℝ) * (q * (1 - q)) ^ k * (q ^ 2 + (1 - q) ^ 2) ^ (n - k)) =
      (n.choose k : ℝ) * (q * (1 - q)) ^ k * (q ^ 2 + (1 - q) ^ 2) ^ (n - k) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  have hpow : (2 * q * (1 - q)) ^ k = (2 : ℝ) ^ k * (q * (1 - q)) ^ k := by rw [mul_assoc, mul_pow]
  rw [hsum, hbinom, hpow]; ring

/-- Nonnegativity of the Case 1 threshold `(1 / 2 - C / 4) * (n - i)` for `C ≤ 2` and `i ≤ n`
(Section 4, line 253). -/
theorem njCase1Threshold_nonneg {C : ℝ} (hC : C ≤ 2) {n i : ℕ} (_hi : i ≤ n) :
    0 ≤ (1 / 2 - C / 4) * ((n - i : ℕ) : ℝ) :=
  mul_nonneg (by linarith) (Nat.cast_nonneg _)

/-- Strict positivity of the Case 1 threshold `(1 / 2 - C / 4) * (n - i)` for `C < 2` and `i < n`
(Section 4, line 253). -/
theorem njCase1Threshold_pos {C : ℝ} (hC : C < 2) {n i : ℕ} (hi : i < n) :
    0 < (1 / 2 - C / 4) * ((n - i : ℕ) : ℝ) :=
  mul_pos (by linarith) (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hi))

/-! ### Binomial Concentration and Crossover-Point Symmetry Bounds -/

private lemma binomial_sum_eq_one (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) = 1 := by
  calc
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)
        = ∑ k ∈ Finset.range (n + 1), r ^ k * (1 - r) ^ (n - k) * (n.choose k : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (r + (1 - r)) ^ n := (add_pow r (1 - r) n).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma binomial_first_moment (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (k : ℝ) * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) = (n : ℝ) * r := by
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) * r ^ (k + 1) *
          (1 - r) ^ (n + 1 - (k + 1)) =
        ((n + 1 : ℕ) : ℝ) * r * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := fun k _ ↦ by
      have hchR : ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast (by have := Nat.add_one_mul_choose_eq n k; linarith :
          (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k)
      rw [Nat.succ_sub_succ_eq_sub, pow_succ']
      calc
        ((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ) * (r * r ^ k) * (1 - r) ^ (n - k)
            = (((k + 1 : ℕ) : ℝ) * ((n + 1).choose (k + 1) : ℝ)) * r * r ^ k *
                (1 - r) ^ (n - k) := by ring
        _ = ((n + 1 : ℕ) : ℝ) * r * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := by
            rw [hchR]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_sum_eq_one, mul_one]

private lemma binomial_second_factorial_moment (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      (k : ℝ) * ((k : ℝ) - 1) * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) =
      (n : ℝ) * ((n : ℝ) - 1) * r ^ 2 := by
  rcases n with _ | _ | n
  · simp
  · simp [Finset.sum_range_succ]
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hk1 : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) * ((n + 1 + 1).choose (0 + 1) : ℝ) *
        r ^ (0 + 1) * (1 - r) ^ (n + 1 + 1 - (0 + 1)) = 0 := by norm_num
    rw [hk1, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * ((n + 2).choose (k + 2) : ℝ) *
          r ^ (k + 2) * (1 - r) ^ (n + 2 - (k + 2)) =
        ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * r ^ 2 *
          ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := fun k _ ↦ by
      have h1 : (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
        have := Nat.add_one_mul_choose_eq n k; linarith
      have h2 : (k + 2) * (n + 2).choose (k + 2) = (n + 2) * (n + 1).choose (k + 1) := by
        have := Nat.add_one_mul_choose_eq (n + 1) (k + 1); linarith
      have h12 : (k + 2) * (k + 1) * (n + 2).choose (k + 2) = (n + 2) * (n + 1) * n.choose k := by
        calc
          (k + 2) * (k + 1) * (n + 2).choose (k + 2)
              = (k + 1) * ((k + 2) * (n + 2).choose (k + 2)) := by ring
          _ = (n + 2) * ((k + 1) * (n + 1).choose (k + 1)) := by rw [h2]; ring
          _ = (n + 2) * (n + 1) * n.choose k := by rw [h1]; ring
      have h12R : ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * ((n + 2).choose (k + 2) : ℝ) =
          ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * (n.choose k : ℝ) := by
        have hcast : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * ((n + 2).choose (k + 2) : ℝ) =
            ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by exact_mod_cast h12
        push_cast at hcast ⊢; linarith
      rw [show n + 2 - (k + 2) = n - k by omega, pow_add _ k 2]
      calc
        ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * ((n + 2).choose (k + 2) : ℝ) *
            (r ^ k * r ^ 2) * (1 - r) ^ (n - k)
            = (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) * ((n + 2).choose (k + 2) : ℝ)) *
                r ^ 2 * r ^ k * (1 - r) ^ (n - k) := by ring
        _ = ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) * r ^ 2 *
              ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := by rw [h12R]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binomial_sum_eq_one, mul_one]

private lemma binomial_variance_identity (r : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
      ((k : ℝ) - (n : ℝ) * r) ^ 2 * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) =
      (n : ℝ) * r * (1 - r) := by
  have hexp : ∀ k ∈ Finset.range (n + 1),
      ((k : ℝ) - (n : ℝ) * r) ^ 2 * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) =
      (k : ℝ) * ((k : ℝ) - 1) * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) +
      (1 - 2 * (n : ℝ) * r) * ((k : ℝ) * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) +
      ((n : ℝ) * r) ^ 2 * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := fun _ _ ↦ by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, binomial_second_factorial_moment,
    binomial_first_moment, binomial_sum_eq_one]; ring

/-- Chebyshev lower-tail bound for `Binomial(n, r)`: for `r ∈ [0, 1]`, `c < r`, and `0 < n`,
`P(Bin(n, r) < c n) ≤ r (1 - r) / ((r - c)^2 n)`. -/
theorem binomial_lower_tail_le {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hcr : c < r)
    {n : ℕ} (hn : 0 < n) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < c * (n : ℝ)),
      (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) ≤
      r * (1 - r) / ((r - c) ^ 2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrc : 0 < r - c := sub_pos.mpr hcr; have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hterm_le : ∀ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < c * (n : ℝ)),
      ((r - c) * (n : ℝ)) ^ 2 * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) ≤
        ((k : ℝ) - (n : ℝ) * r) ^ 2 * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) := fun k hk ↦ by
    have hklt : (k : ℝ) < c * (n : ℝ) := (Finset.mem_filter.mp hk).2
    have hsq : ((r - c) * (n : ℝ)) ^ 2 ≤ ((k : ℝ) - (n : ℝ) * r) ^ 2 := by
      have : (r - c) * (n : ℝ) ≤ (n : ℝ) * r - (k : ℝ) := by linarith
      nlinarith [mul_nonneg hrc.le hn_pos.le]
    calc
      ((r - c) * (n : ℝ)) ^ 2 * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k))
          ≤ ((k : ℝ) - (n : ℝ) * r) ^ 2 * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = ((k : ℝ) - (n : ℝ) * r) ^ 2 * (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) := by ring
  have hsum_le : ((r - c) * (n : ℝ)) ^ 2 *
      ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < c * (n : ℝ)),
        (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) ≤ (n : ℝ) * r * (1 - r) := by
    rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm_le).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
        positivity).trans_eq (binomial_variance_identity r n))
  rw [le_div_iff₀ (by positivity : 0 < (r - c) ^ 2 * (n : ℝ))]
  calc
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < c * (n : ℝ)),
        (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) * ((r - c) ^ 2 * (n : ℝ))
        = (((r - c) * (n : ℝ)) ^ 2 *
            ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < c * (n : ℝ)),
              (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) / (n : ℝ) := by field_simp [hn_pos.ne']
    _ ≤ ((n : ℝ) * r * (1 - r)) / (n : ℝ) := div_le_div_of_nonneg_right hsum_le hn_pos.le
    _ = r * (1 - r) := by field_simp [hn_pos.ne']

private lemma choose_two_mul_succ_cast (m : ℕ) :
    ((2 * m + 1).choose m : ℝ) = ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega
  have hch : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
    rw [← hsymm]; have := Nat.add_one_mul_choose_eq (2 * m) m; linarith
  have hc : ((m : ℝ) + 1) * ((2 * m + 1).choose m : ℝ) =
      (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast hch
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm1]; ring_nf at hc ⊢; linarith

private lemma central_binomial_even_sq_le (m : ℕ) :
    (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 ≤ 1 / (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hch1 : (m + 1) * (2 * m + 2).choose (m + 1) = (2 * m + 2) * (2 * m + 1).choose m := by
      have := Nat.add_one_mul_choose_eq (2 * m + 1) m; linarith
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) =
        2 * ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by
      have hc : ((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ) =
          (2 * (m : ℝ) + 2) * ((2 * m + 1).choose m : ℝ) := by exact_mod_cast hch1
      rw [choose_two_mul_succ_cast m] at hc
      calc
        ((2 * (m + 1)).choose (m + 1) : ℝ)
            = (((m : ℝ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℝ)) / ((m : ℝ) + 1) := by
              field_simp [hm1]
        _ = ((2 * (m : ℝ) + 2) * (((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) *
              ((2 * m).choose m : ℝ))) / ((m : ℝ) + 1) := by rw [hc]
        _ = 2 * ((2 * (m : ℝ) + 1) / ((m : ℝ) + 1)) * ((2 * m).choose m : ℝ) := by field_simp [hm1]
    have hpow : (1 / 2 : ℝ) ^ (2 * (m + 1)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; norm_num
    have hstep : (((2 * (m + 1)).choose (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * (m + 1))) ^ 2 =
        ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) *
          (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by
      rw [hrec, hpow]; field_simp [hm1]; ring
    have hratio : ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) * (1 / (2 * (m : ℝ) + 1)) ≤
        1 / (2 * ((m + 1 : ℕ) : ℝ) + 1) := by
      push_cast; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 2 * (m : ℝ) + 1 by positivity]
    rw [hstep]; exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans hratio

private lemma central_binomial_prob_sq_le (k j : ℕ) :
    ((k.choose j : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  have hmid : (k.choose j : ℝ) * (1 / 2 : ℝ) ^ k ≤ (k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle j k) (by positivity)
  have hsq : ((k.choose j : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 ≤
      ((k.choose (k / 2) : ℝ) * (1 / 2 : ℝ) ^ k) ^ 2 := by
    nlinarith [show 0 ≤ (k.choose j : ℝ) * (1 / 2 : ℝ) ^ k by positivity]
  refine hsq.trans ?_
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm; rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega]
    exact (central_binomial_even_sq_le m).trans
      (by push_cast; exact one_div_le_one_div_of_le (by positivity) (by linarith))
  · subst hm; rw [show (2 * m + 1) / 2 = m by omega]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hstep : (((2 * m + 1).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m + 1)) ^ 2 =
        ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) *
          (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) ^ 2 := by
      rw [choose_two_mul_succ_cast m, pow_succ']; field_simp [hm1]; ring
    have hratio : ((2 * (m : ℝ) + 1) ^ 2 / (4 * ((m : ℝ) + 1) ^ 2)) * (1 / (2 * (m : ℝ) + 1)) ≤
        1 / (((2 * m + 1 : ℕ) : ℝ) + 1) := by
      push_cast; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ 2 * (m : ℝ) + 1 by positivity]
    rw [hstep]
    exact (mul_le_mul_of_nonneg_left (central_binomial_even_sq_le m) (by positivity)).trans hratio

private lemma binomial_half_lower_half_ge (k : ℕ) :
    (1 / 2 : ℝ) ≤
      ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2),
        (k.choose j : ℝ) * (1 / 2 : ℝ) ^ k := by
  let S : Finset ℕ := Finset.range (k + 1)
  let w : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * (1 / 2 : ℝ) ^ k
  have htot : ∑ j ∈ S, w j = 1 := by
    have h := binomial_sum_eq_one (1 / 2 : ℝ) k
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h; rw [← h]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; dsimp [w]
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  have hsplit1 : (∑ j ∈ S, w j) =
      (∑ j ∈ S.filter (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2), w j) +
      (∑ j ∈ S.filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ (k : ℝ) / 2), w j) :=
    (Finset.sum_filter_add_sum_filter_not S (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2) w).symm
  have hhigh_le_low : (∑ j ∈ S.filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ (k : ℝ) / 2), w j) ≤
      ∑ j ∈ S.filter (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2), w j := by
    let T := S.filter (fun j : ℕ ↦ ¬ (j : ℝ) ≤ (k : ℝ) / 2)
    have hinj : Set.InjOn (fun j ↦ k - j) (T : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ heq; dsimp only at heq
      have := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
      have := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1); omega
    have hsub : T.image (fun j ↦ k - j) ⊆ S.filter (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjgt⟩
      have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hjS)
      rw [Finset.mem_filter, Finset.mem_range]; push Not at hjgt
      exact ⟨by omega, by rw [Nat.cast_sub hjk]; linarith⟩
    calc
      ∑ j ∈ T, w j = ∑ j ∈ T, w (k - j) := Finset.sum_congr rfl fun j hj ↦ by
        simp only [w, Nat.choose_symm (Nat.le_of_lt_succ (Finset.mem_range.mp
          (Finset.mem_filter.mp hj).1))]
      _ = ∑ x ∈ T.image (fun j ↦ k - j), w x := (Finset.sum_image hinj).symm
      _ ≤ ∑ j ∈ S.filter (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2), w j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  linarith

/-- Uniform lower bound on the `Binomial(k, 1 / 2)` cumulative probability up to
`⌊(1 / 2 - C / 4) * k⌋` when `0 ≤ C` and `C * k ≤ M₀` (Section 4, Eq. (6)). -/
theorem binomial_half_floor_tail_ge {M₀ ε : ℝ} (_hM₀ : 0 ≤ M₀) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ {k : ℕ} {C : ℝ}, K₀ ≤ k → 0 ≤ C → C * (k : ℝ) ≤ M₀ →
      (1 / 2 - ε / 4 : ℝ) ≤
        (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.Iic ⌊(1 / 2 - C / 4) * (k : ℝ)⌋₊, (k.choose j : ℝ) := by
  let W : ℕ := ⌊M₀ / 4⌋₊ + 3
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((W : ℝ) ^ 2 / (ε / 4) ^ 2)
  refine ⟨K₀, fun {k C} hkK _ hCk ↦ ?_⟩
  let a : ℕ := ⌊(k : ℝ) / 2 - M₀ / 4⌋₊
  let m : ℕ := ⌊(1 / 2 - C / 4) * (k : ℝ)⌋₊
  let b : ℕ := k / 2
  let w : ℕ → ℝ := fun j ↦ (k.choose j : ℝ) * (1 / 2 : ℝ) ^ k
  have hsub : (Finset.range (k + 1)).filter (fun j : ℕ ↦ (j : ℝ) ≤ (k : ℝ) / 2) ⊆
      Finset.Iic m ∪ Finset.Icc a b := by
    intro j hj; rcases Finset.mem_filter.mp hj with ⟨_, hjhalf⟩
    rw [Finset.mem_union, Finset.mem_Iic, Finset.mem_Icc]
    by_cases hjm : j ≤ m
    · exact Or.inl hjm
    · right; push Not at hjm
      have h2j : 2 * j ≤ k := by exact_mod_cast (by linarith : (2 * j : ℝ) ≤ (k : ℝ))
      have hlt_m : (1 / 2 - C / 4) * (k : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_gt : (k : ℝ) / 2 - M₀ / 4 < (j : ℝ) := by
        have : (m : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hjm
        linarith
      refine ⟨?_, by omega⟩
      by_cases ha0 : (k : ℝ) / 2 - M₀ / 4 < 0
      · dsimp [a]; rw [Nat.floor_of_nonpos ha0.le]; exact Nat.zero_le j
      · push Not at ha0
        have hltR : (a : ℝ) < ((j + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.floor_le ha0]
        exact Nat.le_of_lt_succ (by exact_mod_cast hltR)
  have hcard_le : ((Finset.Icc a b).card : ℝ) ≤ (W : ℝ) := by
    rw [Nat.card_Icc]
    have hb_le : (b : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2 * b : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.mul_div_le k 2
      linarith
    have ha_gt : (k : ℝ) / 2 - M₀ / 4 - 1 < (a : ℝ) := by
      have := Nat.lt_floor_add_one ((k : ℝ) / 2 - M₀ / 4); linarith
    have hW_gt : M₀ / 4 + 2 < (W : ℝ) := by
      have := Nat.lt_floor_add_one (M₀ / 4); push_cast [W]; linarith
    by_cases hab : a ≤ b + 1
    · rw [Nat.cast_sub hab]; push_cast; linarith
    · push Not at hab; rw [Nat.sub_eq_zero_of_le hab.le, Nat.cast_zero]; positivity
  have hWne : (W : ℝ) ≠ 0 := by positivity
  have hwin_le : ∑ j ∈ Finset.Icc a b, w j ≤ ε / 4 := by
    have heach : ∀ j ∈ Finset.Icc a b, w j ≤ ε / (4 * (W : ℝ)) := fun j _ ↦ by
      have hsq : w j ^ 2 ≤ (ε / (4 * (W : ℝ))) ^ 2 := by
        have hK_le : (W : ℝ) ^ 2 / (ε / 4) ^ 2 ≤ (k : ℝ) + 1 := by
          have : (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkK
          linarith
        calc
          w j ^ 2 ≤ 1 / ((k : ℝ) + 1) := central_binomial_prob_sq_le k j
          _ ≤ 1 / ((W : ℝ) ^ 2 / (ε / 4) ^ 2) := one_div_le_one_div_of_le (by positivity) hK_le
          _ = (ε / (4 * (W : ℝ))) ^ 2 := by field_simp [hWne, hε.ne']
      nlinarith [show 0 ≤ w j by positivity, show 0 ≤ ε / (4 * (W : ℝ)) by positivity]
    calc
      ∑ j ∈ Finset.Icc a b, w j ≤ ∑ _j ∈ Finset.Icc a b, ε / (4 * (W : ℝ)) :=
        Finset.sum_le_sum heach
      _ = ((Finset.Icc a b).card : ℝ) * (ε / (4 * (W : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (W : ℝ) * (ε / (4 * (W : ℝ))) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = ε / 4 := by field_simp [hWne]
  have hunion_le : ∑ j ∈ Finset.Iic m ∪ Finset.Icc a b, w j ≤
      (∑ j ∈ Finset.Iic m, w j) + (∑ j ∈ Finset.Icc a b, w j) := by
    have := Finset.sum_union_inter (s₁ := Finset.Iic m) (s₂ := Finset.Icc a b) (f := w)
    have : 0 ≤ ∑ j ∈ Finset.Iic m ∩ Finset.Icc a b, w j := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hunion_ge : (1 / 2 : ℝ) ≤ (∑ j ∈ Finset.Iic m, w j) + (∑ j ∈ Finset.Icc a b, w j) :=
    (binomial_half_lower_half_ge k).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans hunion_le)
  have hrew : (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.Iic m, (k.choose j : ℝ) = ∑ j ∈ Finset.Iic m, w j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hrew]; linarith

/-- Symmetry of the two-mode conditional probability ratio under `(A, B, p) ↔ (B, A, 1 - p)`:
`twoModePredictedRatio n C RT A B (1 - p) = 1 - twoModePredictedRatio n C RT B A p`. -/
theorem twoModePredictedRatio_symm (n : ℕ) (C RT : ℝ) (A B : PairingProfile n) (p : ℝ) :
    twoModePredictedRatio n C RT A B (1 - p) = 1 - twoModePredictedRatio n C RT B A p := by
  have hmix : mixedAuxData (binaryAuxData A) (binaryAuxData B) (1 - p) =
      mixedAuxData (binaryAuxData B) (binaryAuxData A) p := by
    ext i; simp only [mixedAuxData_apply]; ring
  rw [twoModePredictedRatio_def, twoModePredictedRatio_def, hmix]
  set E := njEnergy C (mixedAuxData (binaryAuxData B) (binaryAuxData A) p)
  have hposA : 0 < boltzmannProb E RT A := by
    rw [boltzmannProb_def]; exact div_pos (Real.exp_pos _) (partitionFunction_pos E RT)
  have hposB := boltzmannProb_nonneg E RT B
  have hne1 : boltzmannProb E RT A + boltzmannProb E RT B ≠ 0 := by linarith
  have hne2 : boltzmannProb E RT B + boltzmannProb E RT A ≠ 0 := by linarith
  field_simp [hne1, hne2]; ring

/-- Symmetry of the two-class total variation distance under `(A, B, p) ↔ (B, A, 1 - p)`. -/
theorem twoClassTVD_twoModePredictedRatio_symm (n : ℕ) (C RT : ℝ)
    (A B : PairingProfile n) (p : ℝ) :
    twoClassTVD (1 - p) (twoModePredictedRatio n C RT A B (1 - p)) =
      twoClassTVD p (twoModePredictedRatio n C RT B A p) := by
  rw [twoClassTVD_def, twoClassTVD_def, twoModePredictedRatio_symm, abs_sub_comm]; congr 1; ring

/-! ### High-Probability Reconstruction Failure (Theorem 1) -/

/-- Regime threshold `C_n^* = RT log 9 / ((3 / 10) C_q n)` separating small-`C` uncentered
crossovers from large-`C` narrow crossover windows (Section 4, line 238). -/
noncomputable def njCutoff (C_q RT : ℝ) (n : ℕ) : ℝ :=
  RT * Real.log 9 / ((3 / 10 : ℝ) * C_q * (n : ℝ))

/-- Unfolding lemma for `njCutoff`. -/
theorem njCutoff_def (C_q RT : ℝ) (n : ℕ) :
    njCutoff C_q RT n = RT * Real.log 9 / ((3 / 10 : ℝ) * C_q * (n : ℝ)) := by
  unfold njCutoff; rfl

private def highTVDEvent (n : ℕ) (C RT : ℝ) : Set (PairingProfile n × PairingProfile n) :=
  {AB | ∃ p ∈ Set.Icc (0 : ℝ) 1,
    (1 / 4 : ℝ) ≤ twoClassTVD p (twoModePredictedRatio n C RT AB.1 AB.2 p)}

private lemma case1_left_subset_highTVDEvent {n : ℕ} {C RT : ℝ} (hC : 0 < C) (hC2 : C < 2)
    (hRT : 0 < RT) (K₁ : ℕ) (hK₁ : 1 ≤ K₁) :
    {AB : PairingProfile n × PairingProfile n |
      K₁ ≤ pairedSymmDiffCount AB.1 AB.2 ∧
        pairedDiffCount AB.1 AB.2 ≤ ⌊(1 / 2 - C / 4) * (pairedSymmDiffCount AB.1 AB.2 : ℝ)⌋₊} ⊆
      highTVDEvent n C RT := by
  rintro ⟨A, B⟩ ⟨hkK₁, hjfloor⟩
  have hΔ : 0 < pairedSymmDiffCount A B := lt_of_lt_of_le (by omega) hkK₁
  have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
  have hthr : 0 ≤ (1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ) :=
    mul_nonneg (by linarith) hΔ_pos.le
  have hj_le : (pairedDiffCount A B : ℝ) ≤ (1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ) :=
    (by exact_mod_cast hjfloor : (pairedDiffCount A B : ℝ) ≤
      (⌊(1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le hthr)
  have hp_star : (3 / 4 : ℝ) ≤ njCrossoverPoint C A B := by
    rw [njCrossoverPoint_def]
    have hdiv :
        (pairedDiffCount A B : ℝ) / (C * (pairedSymmDiffCount A B : ℝ)) ≤ 1 / (2 * C) - 1 / 4 := by
      rw [div_le_iff₀ (mul_pos hC hΔ_pos)]
      have hmul : (1 / (2 * C) - 1 / 4) * (C * (pairedSymmDiffCount A B : ℝ)) =
          (1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ) := by field_simp [hC.ne']
      linarith
    linarith
  obtain ⟨hpI, htvd⟩ := case1_tvd_lower_bound hC hRT hΔ hp_star
  exact ⟨min (njCrossoverPoint C A B) 1, ⟨by linarith [hpI.1], hpI.2⟩, htvd⟩

private lemma bernoulli_pair_rate_bounds {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 2 * q * (1 - q) ∧ 0 < 1 - 2 * q * (1 - q) ∧
      1 - 2 * q * (1 - q) = q ^ 2 + (1 - q) ^ 2 ∧ q * (1 - q) < 2 * q * (1 - q) := by
  have hpos : 0 < q * (1 - q) := mul_pos hq.1 (sub_pos.mpr hq.2)
  have h1r : 1 - 2 * q * (1 - q) = q ^ 2 + (1 - q) ^ 2 := by ring
  refine ⟨by linarith, ?_, h1r, by linarith⟩
  rw [h1r]; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hq.1) (sq_nonneg _)

/-- Case 1 (`C ≤ C_n^*`) of Theorem 1 (lines 245–296): for `q ∈ (0, 1)`, `0 < RT`, and any
`ε > 0`, for all sufficiently large `n` and all `C ∈ (0, C_n^*]`, with probability at least `1 - ε`
there exists a conformational ratio `p ∈ [0, 1]` with two-class TVD at least `1 / 4`. -/
theorem probabilisticLimit_case1 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {RT : ℝ} (hRT : 0 < RT) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C ∈ Set.Ioc (0 : ℝ) (njCutoff (q * (1 - q)) RT n),
      1 - ε ≤ (randomStructurePairMeasure q n).real
        {AB : PairingProfile n × PairingProfile n |
          ∃ p ∈ Set.Icc (0 : ℝ) 1,
            (1 / 4 : ℝ) ≤ twoClassTVD p (twoModePredictedRatio n C RT AB.1 AB.2 p)} := by
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, fun n _ C _ ↦ ?_⟩
    have : 0 ≤ (randomStructurePairMeasure q n).real (highTVDEvent n C RT) :=
      MeasureTheory.measureReal_nonneg
    change 1 - ε ≤ (randomStructurePairMeasure q n).real (highTVDEvent n C RT); linarith
  push Not at hε1
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  let C_q : ℝ := q * (1 - q); have hCq : 0 < C_q := mul_pos hq.1 (sub_pos.mpr hq.2)
  let r : ℝ := 2 * q * (1 - q)
  obtain ⟨hr_pos, h1r_pos, h1r_eq, _⟩ := bernoulli_pair_rate_bounds hq
  let M₀ : ℝ := RT * Real.log 9 / ((3 / 10 : ℝ) * C_q)
  have hlog9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
  have hM₀ : 0 ≤ M₀ := div_nonneg (mul_nonneg hRT.le hlog9) (mul_nonneg (by norm_num) hCq.le)
  obtain ⟨K₀, hK₀⟩ := binomial_half_floor_tail_ge hM₀ hε
  let K₁ : ℕ := max K₀ 1
  obtain ⟨N_cut, hN_cut⟩ := exists_nat_gt (M₀ / 2)
  obtain ⟨N_tail, hN_tail⟩ := exists_nat_gt (r * (1 - r) / ((r / 2) ^ 2 * (ε / 4)))
  obtain ⟨N_mean, hN_mean⟩ := exists_nat_gt (2 * (K₁ : ℝ) / r)
  refine ⟨max (max N_cut N_tail) (max N_mean (K₁ + 1)), fun n hn C hC ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hC_pos : 0 < C := hC.1; have hC_le_cut : C ≤ njCutoff C_q RT n := hC.2
  have hCn_M₀ : njCutoff C_q RT n * (n : ℝ) = M₀ := by
    rw [njCutoff_def]; dsimp [M₀]; field_simp [hCq.ne', hn_pos.ne']
  have hC_lt_two : C < 2 := by
    have hn_gt : M₀ / 2 < (n : ℝ) :=
      hN_cut.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_left _ _)).trans hn)
    have hcut_lt : njCutoff C_q RT n < 2 := by
      rw [njCutoff_def, div_lt_iff₀ (mul_pos (mul_pos (by norm_num) hCq) hn_pos)]
      have hM : M₀ < 2 * (n : ℝ) := by linarith
      dsimp [M₀] at hM; rw [div_lt_iff₀ (mul_pos (by norm_num) hCq)] at hM; linarith
    exact hC_le_cut.trans_lt hcut_lt
  let E_left : Set (PairingProfile n × PairingProfile n) :=
    {AB | K₁ ≤ pairedSymmDiffCount AB.1 AB.2 ∧
      pairedDiffCount AB.1 AB.2 ≤ ⌊(1 / 2 - C / 4) * (pairedSymmDiffCount AB.1 AB.2 : ℝ)⌋₊}
  let E_right : Set (PairingProfile n × PairingProfile n) :=
    {AB | K₁ ≤ pairedSymmDiffCount AB.1 AB.2 ∧
      pairedDiffCount AB.2 AB.1 ≤ ⌊(1 / 2 - C / 4) * (pairedSymmDiffCount AB.1 AB.2 : ℝ)⌋₊}
  have hleft_sub : E_left ⊆ highTVDEvent n C RT :=
    case1_left_subset_highTVDEvent hC_pos hC_lt_two hRT K₁ (le_max_right _ _)
  have hright_eq : E_right = Prod.swap ⁻¹' E_left := by
    ext ⟨A, B⟩; simp [E_left, E_right, pairedSymmDiffCount_comm A B]
  have hright_sub : E_right ⊆ highTVDEvent n C RT := by
    rintro ⟨A, B⟩ hAB; rw [hright_eq] at hAB; obtain ⟨p, hpI, htvd⟩ := hleft_sub hAB
    refine ⟨1 - p, ⟨sub_nonneg.mpr hpI.2, by linarith [hpI.1]⟩, ?_⟩
    rw [twoClassTVD_twoModePredictedRatio_symm]; exact htvd
  have hdisj : Disjoint E_left E_right := by
    rw [Set.disjoint_left]; rintro ⟨A, B⟩ ⟨hkK₁, h1⟩ ⟨_, h2⟩
    have hΔ : 0 < pairedSymmDiffCount A B := lt_of_lt_of_le (by omega) hkK₁
    have hΔ_pos : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) := Nat.cast_pos.mpr hΔ
    have hthr : 0 ≤ (1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ) :=
      mul_nonneg (by linarith) hΔ_pos.le
    have h1R : (pairedDiffCount A B : ℝ) ≤ (1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ) :=
      (by exact_mod_cast h1 : (pairedDiffCount A B : ℝ) ≤
        (⌊(1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le hthr)
    have h2R : (pairedDiffCount B A : ℝ) ≤ (1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ) :=
      (by exact_mod_cast h2 : (pairedDiffCount B A : ℝ) ≤
        (⌊(1 / 2 - C / 4) * (pairedSymmDiffCount A B : ℝ)⌋₊ : ℝ)).trans (Nat.floor_le hthr)
    have hsumR : (pairedSymmDiffCount A B : ℝ) =
        (pairedDiffCount A B : ℝ) + (pairedDiffCount B A : ℝ) := by
      exact_mod_cast pairedSymmDiffCount_def A B
    have : 0 < C * (pairedSymmDiffCount A B : ℝ) := mul_pos hC_pos hΔ_pos
    linarith
  have := isProbabilityMeasure_randomStructurePairMeasure hqIcc n
  have hleft_prob : (1 / 2 - ε / 2 : ℝ) ≤ (randomStructurePairMeasure q n).real E_left := by
    let f : ℕ → Set (PairingProfile n × PairingProfile n) := fun k ↦
      {AB | pairedSymmDiffCount AB.1 AB.2 = k ∧
        pairedDiffCount AB.1 AB.2 ≤ ⌊(1 / 2 - C / 4) * (k : ℝ)⌋₊}
    have hdisj_k : (Finset.Icc K₁ n : Set ℕ).PairwiseDisjoint f := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
    have hunion_sub : (⋃ k ∈ Finset.Icc K₁ n, f k) ⊆ E_left := by
      intro AB hAB; rcases Set.mem_iUnion₂.mp hAB with ⟨k, hk, rfl, hj⟩
      exact ⟨(Finset.mem_Icc.mp hk).1, hj⟩
    have hsum_k : (∑ k ∈ Finset.Icc K₁ n, (randomStructurePairMeasure q n).real (f k)) ≤
        (randomStructurePairMeasure q n).real E_left := by
      rw [← MeasureTheory.measureReal_biUnion_finset hdisj_k fun _ _ ↦ MeasurableSet.of_discrete]
      exact MeasureTheory.measureReal_mono hunion_sub
    have hk_term : ∀ k ∈ Finset.Icc K₁ n,
        (1 / 2 - ε / 4 : ℝ) * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) ≤
        (randomStructurePairMeasure q n).real (f k) := fun k hk ↦ by
      have hk1 : K₁ ≤ k := (Finset.mem_Icc.mp hk).1; have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
      have hCk_le : C * (k : ℝ) ≤ M₀ :=
        (mul_le_mul hC_le_cut (by exact_mod_cast hkn : (k : ℝ) ≤ (n : ℝ)) (Nat.cast_nonneg k) (by
          rw [njCutoff_def]; exact div_nonneg (mul_nonneg hRT.le hlog9)
            (mul_nonneg (mul_nonneg (by norm_num) hCq.le) hn_pos.le))).trans_eq hCn_M₀
      have hinner := hK₀ ((le_max_left _ _).trans hk1) hC_pos.le hCk_le
      let m : ℕ := ⌊(1 / 2 - C / 4) * (k : ℝ)⌋₊
      have hm_le_k : m ≤ k := by
        have hmR : (m : ℝ) ≤ (1 / 2 - C / 4) * (k : ℝ) :=
          Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg k))
        exact_mod_cast (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity] : (m : ℝ) ≤ (k : ℝ))
      let g : ℕ → Set (PairingProfile n × PairingProfile n) := fun j ↦
        {AB | pairedSymmDiffCount AB.1 AB.2 = k ∧ pairedDiffCount AB.1 AB.2 = j}
      have hdisj_j : (Finset.Iic m : Set ℕ).PairwiseDisjoint g := fun _ _ _ _ hne ↦
        Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
      have hunion_j : (⋃ j ∈ Finset.Iic m, g j) = f k := by ext AB; simp [g, f, m]
      rw [← hunion_j,
        MeasureTheory.measureReal_biUnion_finset hdisj_j fun _ _ ↦ MeasurableSet.of_discrete,
        Finset.sum_congr rfl fun j hj ↦ prob_pairedSymmDiffCount_and_pairedDiffCount hqIcc hkn
          ((Finset.mem_Iic.mp hj).trans hm_le_k)]
      have hfactor : (∑ j ∈ Finset.Iic m, (n.choose k : ℝ) * (k.choose j : ℝ) *
            (q * (1 - q)) ^ k * (q ^ 2 + (1 - q) ^ 2) ^ (n - k)) =
          ((1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.Iic m, (k.choose j : ℝ)) *
            ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := by
        rw [h1r_eq, mul_assoc ((1 / 2 : ℝ) ^ k), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h2 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        dsimp [r]; rw [mul_assoc (2 : ℝ), mul_pow (2 : ℝ) (q * (1 - q)) k]
        calc
          (n.choose k : ℝ) * (k.choose j : ℝ) * (q * (1 - q)) ^ k *
              (q ^ 2 + (1 - q) ^ 2) ^ (n - k)
              = ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * ((n.choose k : ℝ) * (k.choose j : ℝ) *
                  (q * (1 - q)) ^ k * (q ^ 2 + (1 - q) ^ 2) ^ (n - k)) := by rw [h2, one_mul]
          _ = (1 / 2 : ℝ) ^ k * ((k.choose j : ℝ) * ((n.choose k : ℝ) *
                ((2 : ℝ) ^ k * (q * (1 - q)) ^ k) * (q ^ 2 + (1 - q) ^ 2) ^ (n - k))) := by ring
      rw [hfactor]; exact mul_le_mul_of_nonneg_right hinner (by positivity)
    have hlow_tail :
        ∑ k ∈ Finset.range K₁, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) ≤ ε / 4 := by
      have hsub_r : Finset.range K₁ ⊆
          (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < (r / 2) * (n : ℝ)) := fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by have := Finset.mem_range.mp hk; omega, ?_⟩
        have hgt_mean : 2 * (K₁ : ℝ) / r < (n : ℝ) := hN_mean.trans_le
          (by exact_mod_cast (le_trans (le_max_left _ _) (le_max_right _ _)).trans hn)
        rw [div_lt_iff₀ hr_pos] at hgt_mean
        have hkR : (k : ℝ) < (K₁ : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
        linarith
      have hcheb := binomial_lower_tail_le hr_pos.le (by linarith) (by linarith : r / 2 < r)
        (by omega : 0 < n)
      have htail_bound : r * (1 - r) / ((r - r / 2) ^ 2 * (n : ℝ)) ≤ ε / 4 := by
        have hgt : r * (1 - r) / ((r / 2) ^ 2 * (ε / 4)) < (n : ℝ) := hN_tail.trans_le
          (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_left _ _)).trans hn)
        rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos (half_pos hr_pos)) (by linarith))] at hgt
        rw [div_le_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) hn_pos)]
        have : r - r / 2 = r / 2 := by ring
        rw [this]; linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_r fun _ _ _ ↦ by positivity).trans
        (hcheb.trans htail_bound)
    have hsplit_n : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) =
        (∑ k ∈ Finset.range K₁, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) +
        (∑ k ∈ Finset.Icc K₁ n, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := by
      have h := Finset.sum_range_add_sum_Ico (fun k ↦ (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k))
        (show K₁ ≤ n + 1 by omega)
      have hIco : Finset.Ico K₁ (n + 1) = Finset.Icc K₁ n := by ext x; simp
      rw [hIco] at h; exact h.symm
    have hIcc_ge : 1 - ε / 4 ≤
        ∑ k ∈ Finset.Icc K₁ n, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) := by
      have := binomial_sum_eq_one r n; linarith
    calc
      (1 / 2 - ε / 2 : ℝ) ≤ (1 / 2 - ε / 4) * (1 - ε / 4) := by nlinarith
      _ ≤ (1 / 2 - ε / 4) *
            ∑ k ∈ Finset.Icc K₁ n, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) :=
        mul_le_mul_of_nonneg_left hIcc_ge (by linarith)
      _ = ∑ k ∈ Finset.Icc K₁ n,
            (1 / 2 - ε / 4) * ((n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.Icc K₁ n, (randomStructurePairMeasure q n).real (f k) :=
        Finset.sum_le_sum hk_term
      _ ≤ (randomStructurePairMeasure q n).real E_left := hsum_k
  have hright_prob : (1 / 2 - ε / 2 : ℝ) ≤ (randomStructurePairMeasure q n).real E_right := by
    rw [hright_eq, randomStructurePairMeasure_swap_real hqIcc]; exact hleft_prob
  calc
    1 - ε = (1 / 2 - ε / 2) + (1 / 2 - ε / 2) := by ring
    _ ≤ (randomStructurePairMeasure q n).real E_left +
          (randomStructurePairMeasure q n).real E_right := add_le_add hleft_prob hright_prob
    _ = (randomStructurePairMeasure q n).real (E_left ∪ E_right) :=
      (MeasureTheory.measureReal_union hdisj MeasurableSet.of_discrete).symm
    _ ≤ (randomStructurePairMeasure q n).real (highTVDEvent n C RT) :=
      MeasureTheory.measureReal_mono (Set.union_subset hleft_sub hright_sub)

/-- Case 2 (`C ≥ C_n^*`) of Theorem 1 (lines 306–341): for `q ∈ (0, 1)`, `0 < RT`, and any
`ε > 0`, for all sufficiently large `n` and all `C ≥ C_n^*`, with probability at least `1 - ε`
there exists a conformational ratio `p ∈ [0, 1]` with two-class TVD at least `1 / 4`. -/
theorem probabilisticLimit_case2 {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {RT : ℝ} (hRT : 0 < RT) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ C : ℝ, njCutoff (q * (1 - q)) RT n ≤ C →
      1 - ε ≤ (randomStructurePairMeasure q n).real
        {AB : PairingProfile n × PairingProfile n |
          ∃ p ∈ Set.Icc (0 : ℝ) 1,
            (1 / 4 : ℝ) ≤ twoClassTVD p (twoModePredictedRatio n C RT AB.1 AB.2 p)} := by
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  let C_q : ℝ := q * (1 - q); have hCq : 0 < C_q := mul_pos hq.1 (sub_pos.mpr hq.2)
  let r : ℝ := 2 * q * (1 - q)
  obtain ⟨hr_pos, _, h1r_eq, hCq_lt_r⟩ := bernoulli_pair_rate_bounds hq
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (r * (1 - r) / ((r - C_q) ^ 2 * ε))
  refine ⟨max N₀ 1, fun n hn C hC ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hn)
  have hden_cut : 0 < (3 / 10 : ℝ) * C_q * (n : ℝ) := mul_pos (mul_pos (by norm_num) hCq) hn_pos
  have hcut_pos : 0 < njCutoff C_q RT n := by
    rw [njCutoff_def]; exact div_pos (mul_pos hRT (Real.log_pos (by norm_num))) hden_cut
  have hC_pos : 0 < C := hcut_pos.trans_le hC
  let E_low : Set (PairingProfile n × PairingProfile n) :=
    {AB | (pairedSymmDiffCount AB.1 AB.2 : ℝ) < C_q * (n : ℝ)}
  have hcomp_sub : E_lowᶜ ⊆ highTVDEvent n C RT := by
    rintro ⟨A, B⟩ hAB; rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hAB
    have hΔ_pos_R : (0 : ℝ) < (pairedSymmDiffCount A B : ℝ) :=
      lt_of_lt_of_le (mul_pos hCq hn_pos) hAB
    have hΔ : 0 < pairedSymmDiffCount A B := Nat.cast_pos.mp hΔ_pos_R
    have hwidth : RT * Real.log 9 / (C * (pairedSymmDiffCount A B : ℝ)) ≤ 3 / 10 := by
      rw [div_le_iff₀ (mul_pos hC_pos hΔ_pos_R)]
      have hcut_mul : RT * Real.log 9 ≤ C * ((3 / 10 : ℝ) * C_q * (n : ℝ)) := by
        have := hC; rw [njCutoff_def, div_le_iff₀ hden_cut] at this; exact this
      exact hcut_mul.trans (by nlinarith)
    exact case2_tvd_lower_bound hC_pos hRT hΔ hwidth
  have := isProbabilityMeasure_randomStructurePairMeasure hqIcc n
  have hlow_prob : (randomStructurePairMeasure q n).real E_low ≤ ε := by
    let f : ℕ → Set (PairingProfile n × PairingProfile n) := fun k ↦
      {AB | pairedSymmDiffCount AB.1 AB.2 = k}
    let S_low : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ ↦ (k : ℝ) < C_q * (n : ℝ))
    have hdisj_k : (S_low : Set ℕ).PairwiseDisjoint f := fun _ _ _ _ hne ↦
      Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
    have hE_eq : E_low = ⋃ k ∈ S_low, f k := by
      ext AB; simp only [E_low, S_low, f, Set.mem_ofPred_eq, Set.mem_iUnion,
        Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ ⟨pairedSymmDiffCount AB.1 AB.2,
        ⟨Nat.lt_succ_of_le (pairedSymmDiffCount_le AB.1 AB.2), h⟩, rfl⟩,
        fun ⟨_, ⟨_, h⟩, heq⟩ ↦ heq ▸ h⟩
    rw [hE_eq,
      MeasureTheory.measureReal_biUnion_finset hdisj_k fun _ _ ↦ MeasurableSet.of_discrete,
      Finset.sum_congr rfl fun k hk ↦ by
        rw [prob_pairedSymmDiffCount_eq hqIcc
          (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hk).1)), ← h1r_eq]]
    have hcheb : ∑ k ∈ S_low, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k) ≤
        r * (1 - r) / ((r - C_q) ^ 2 * (n : ℝ)) :=
      binomial_lower_tail_le hr_pos.le (by linarith) hCq_lt_r (by omega : 0 < n)
    have hgt : r * (1 - r) / ((r - C_q) ^ 2 * ε) < (n : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (le_trans (le_max_left _ _) hn))
    rw [div_lt_iff₀ (mul_pos (sq_pos_of_pos (sub_pos.mpr hCq_lt_r)) hε)] at hgt
    rw [le_div_iff₀ (mul_pos (sq_pos_of_pos (sub_pos.mpr hCq_lt_r)) hn_pos)] at hcheb
    have hmul_le : (∑ k ∈ S_low, (n.choose k : ℝ) * r ^ k * (1 - r) ^ (n - k)) *
        ((r - C_q) ^ 2 * (n : ℝ)) ≤ ε * ((r - C_q) ^ 2 * (n : ℝ)) := by
      have : (n : ℝ) * ((r - C_q) ^ 2 * ε) = ε * ((r - C_q) ^ 2 * (n : ℝ)) := by ring
      linarith
    exact le_of_mul_le_mul_right hmul_le (mul_pos (sq_pos_of_pos (sub_pos.mpr hCq_lt_r)) hn_pos)
  have hcomp_prob : 1 - ε ≤ (randomStructurePairMeasure q n).real E_lowᶜ := by
    have := MeasureTheory.probReal_add_probReal_compl (μ := randomStructurePairMeasure q n)
      (s := E_low) MeasurableSet.of_discrete
    linarith
  exact hcomp_prob.trans (MeasureTheory.measureReal_mono hcomp_sub)

/-- Theorem 1 (lines 169–170): for any fixed pairing probability `q ∈ (0, 1)`, weighting parameter
`C > 0`, and thermal energy `RT > 0`, as sequence length `n → ∞`, the probability under
`randomStructurePairMeasure q n` that two randomly chosen pairing profiles admit a conformational
ratio `p ∈ [0, 1]` whose Nussinov–Jacobson two-class total variation distance is at least `1 / 4`
converges to `1`. -/
theorem tendsto_prob_exists_high_tvd {q C RT : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hC : 0 < C) (hRT : 0 < RT) :
    Filter.Tendsto
      (fun n ↦ (randomStructurePairMeasure q n).real
        {AB : PairingProfile n × PairingProfile n |
          ∃ p ∈ Set.Icc (0 : ℝ) 1,
            (1 / 4 : ℝ) ≤ twoClassTVD p (twoModePredictedRatio n C RT AB.1 AB.2 p)})
      Filter.atTop (nhds 1) := by
  have hqIcc : q ∈ Set.Icc (0 : ℝ) 1 := ⟨hq.1.le, hq.2.le⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := probabilisticLimit_case1 hq hRT (half_pos hε)
  obtain ⟨N₂, hN₂⟩ := probabilisticLimit_case2 hq hRT (half_pos hε)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have := isProbabilityMeasure_randomStructurePairMeasure hqIcc n
  have hprob_ge : 1 - ε / 2 ≤ (randomStructurePairMeasure q n).real (highTVDEvent n C RT) := by
    rcases le_total C (njCutoff (q * (1 - q)) RT n) with hle | hge
    · exact hN₁ n (le_trans (le_max_left _ _) hn) C ⟨hC, hle⟩
    · exact hN₂ n (le_trans (le_max_right _ _) hn) C hge
  have hprob_le : (randomStructurePairMeasure q n).real (highTVDEvent n C RT) ≤ 1 := by
    have := MeasureTheory.probReal_add_probReal_compl (μ := randomStructurePairMeasure q n)
      (s := highTVDEvent n C RT) MeasurableSet.of_discrete
    have : 0 ≤ (randomStructurePairMeasure q n).real (highTVDEvent n C RT)ᶜ :=
      MeasureTheory.measureReal_nonneg
    linarith
  rw [Real.dist_eq]; change |(randomStructurePairMeasure q n).real (highTVDEvent n C RT) - 1| < ε
  rw [abs_of_nonpos (sub_nonpos.mpr hprob_le)]; linarith

end Papers.arxiv_1801_03055
