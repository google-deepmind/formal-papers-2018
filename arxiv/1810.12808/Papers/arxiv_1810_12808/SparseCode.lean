module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João F. Doriguello, Ashley Montanaro,
   "Quantum sketching protocols for Hamming distance and beyond", arXiv:1810.12808,
   https://arxiv.org/abs/1810.12808, DOI: https://doi.org/10.1103/PhysRevA.99.062331. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.InformationTheory.Hamming

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.SymmDiff
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Sparse Random Linear Codes over `𝔽₂` (Lemma 2)

Formalization of Lemma 2 of João F. Doriguello and Ashley Montanaro,
*Quantum sketching protocols for Hamming distance and beyond* (`arXiv:1810.12808`), together
with a disproof of the boundary case `d = 1` under the source paper's literal entry probability
`p = 1 / (2 * d)` and its sharp repair at `p = 1 / (4 * d)` (which yields the source proof's
exact formula `(1 - (1 - 1 / (2 * d)) ^ |z|) / 2` for all `d ≥ 1`), as well as the `d ≥ 2`
companion for `p = 1 / (2 * d)`.

## Main definitions

- `hammingWeight`, `bitXor`, `f2Dot`, `f2MulVec`: binary vector operations over `𝔽₂`.
- `randomF2RowPMF`, `randomF2MatrixPMF`: i.i.d. `Bernoulli(p)` random `𝔽₂` row and matrix
  distributions.
- `sparseProb`, `sparseDelta1`, `sparseDelta2`: entry probability `1 / (4 * d)` and separation
  thresholds `δ₁ < δ₂` matching the source proof's equations.

## Main results

- `prob_f2Dot_true`: exact parity probability `Pr[(Az)_i = 1] = (1 - (1 - 2p)^|z|) / 2`.
- `lemma2_literal_counterexample_d_eq_one`: at `d = 1` with `p = 1 / (2 * d) = 1 / 2`, no
  `δ₁ < δ₂` satisfy the stated concentration inequalities simultaneously for all `N, η`.
- `sparseDelta_gap_lower`, `sparseDelta_gap_upper`: `ε / 16 ≤ δ₂ - δ₁ ≤ ε / 2` for `d ≥ 1`,
  `0 < ε ≤ 1`.
- `lemma2_upper_tail`, `lemma2_lower_tail`: Hoeffding concentration bounds `≤ exp(-2 N η²)`
  for `|z| ≤ d` and `|z| ≥ (1 + ε) * d`.
- `exists_sparseF2Matrix`: union-bound existence of a fixed deterministic `N × n` matrix `A`
  separating all `z ∈ {0, 1}^n` with `|z| ≤ d` from `|z| ≥ (1 + ε) * d`.
-/

public section

namespace Papers.arxiv_1810_12808

open Cslib.Probability.PMF Finset
open scoped unitInterval

/-! ### Binary vector operations over `𝔽₂` -/

/-- Hamming weight `|z|` of a binary vector `z : Fin n → Bool`, i.e., number of `true` entries. -/
def hammingWeight {n : ℕ} (z : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ z i = true).card

/-- Bitwise XOR of two `n`-bit strings. -/
def bitXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i) (y i)

/-- The Hamming weight of `bitXor x y` equals `hammingDist x y`. -/
theorem hammingWeight_bitXor {n : ℕ} (x y : Fin n → Bool) :
    hammingWeight (bitXor x y) = hammingDist x y := by
  unfold hammingWeight bitXor hammingDist
  refine congrArg Finset.card ?_
  ext i
  cases x i <;> cases y i <;> simp

/-- Hamming weight equals Hamming distance to the all-false vector. -/
theorem hammingWeight_eq_hammingDist_false {n : ℕ} (z : Fin n → Bool) :
    hammingWeight z = hammingDist z (fun _ ↦ false) := by
  unfold hammingWeight hammingDist
  refine congrArg Finset.card ?_
  ext i
  simp

/-- Inner product over `𝔽₂` of two `n`-bit vectors, returning `true` iff an odd number of
coordinates are both `true`. -/
def f2Dot {n : ℕ} (a z : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i ↦ a i = true ∧ z i = true).card % 2 = 1)

/-- Matrix-vector product `A * z` over `𝔽₂` for an `N × n` Boolean matrix `A`. -/
def f2MulVec {N n : ℕ} (A : Fin N → Fin n → Bool) (z : Fin n → Bool) : Fin N → Bool :=
  fun i ↦ f2Dot (A i) z

/-- Parity of a filtered finset over symmetric difference equals XOR of parities. -/
private theorem parity_symmDiff {α : Type*} [DecidableEq α] (s t : Finset α) :
    decide ((symmDiff s t).card % 2 = 1) =
      xor (decide (s.card % 2 = 1)) (decide (t.card % 2 = 1)) := by
  have hcard : (symmDiff s t).card + 2 * (s ∩ t).card = s.card + t.card := by
    have h1 : symmDiff s t = (s \ t) ∪ (t \ s) := rfl
    have hdisj : Disjoint (s \ t) (t \ s) := disjoint_sdiff_sdiff
    rw [h1, card_union_of_disjoint hdisj]
    have hs := card_sdiff_add_card_inter s t
    have ht := card_sdiff_add_card_inter t s
    rw [inter_comm] at ht
    omega
  have hmod : (symmDiff s t).card % 2 = (s.card + t.card) % 2 := by omega
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one s.card with hs | hs <;>
    rcases Nat.mod_two_eq_zero_or_one t.card with ht | ht <;>
    simp [Nat.add_mod, hs, ht]

/-- `f2Dot` is linear in its second argument with respect to `bitXor`. -/
theorem f2Dot_bitXor {n : ℕ} (a x y : Fin n → Bool) :
    f2Dot a (bitXor x y) = xor (f2Dot a x) (f2Dot a y) := by
  unfold f2Dot bitXor
  have hfilt : (Finset.univ.filter fun i ↦ a i = true ∧ xor (x i) (y i) = true) =
      symmDiff (Finset.univ.filter fun i ↦ a i = true ∧ x i = true)
        (Finset.univ.filter fun i ↦ a i = true ∧ y i = true) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_symmDiff]
    cases a i <;> cases x i <;> cases y i <;> decide
  rw [hfilt]
  exact parity_symmDiff _ _

/-- `f2MulVec` is linear with respect to `bitXor`. -/
theorem f2MulVec_bitXor {N n : ℕ} (A : Fin N → Fin n → Bool) (x y : Fin n → Bool) :
    f2MulVec A (bitXor x y) = bitXor (f2MulVec A x) (f2MulVec A y) := by
  ext i
  exact f2Dot_bitXor (A i) x y

/-- The Hamming distance between `A x` and `A y` equals the Hamming weight of `A (x ⊕ y)`. -/
theorem hammingDist_f2MulVec {N n : ℕ} (A : Fin N → Fin n → Bool) (x y : Fin n → Bool) :
    hammingDist (f2MulVec A x) (f2MulVec A y) = hammingWeight (f2MulVec A (bitXor x y)) := by
  rw [f2MulVec_bitXor, hammingWeight_bitXor]

/-! ### Random `𝔽₂` row and matrix distributions -/

/-- Distribution of a single random row in `{0, 1}^n` with independent `Bernoulli(p)` entries. -/
noncomputable def randomF2RowPMF (n : ℕ) (p : I) : PMF (Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin n ↦ coin p)

/-- Distribution of a random `N × n` matrix over `𝔽₂` with independent `Bernoulli(p)` entries. -/
noncomputable def randomF2MatrixPMF (N n : ℕ) (p : I) : PMF (Fin N → Fin n → Bool) :=
  Cslib.Probability.PMF.pi (fun _ : Fin N ↦ randomF2RowPMF n p)

/-- Exact probability that an i.i.d. `Bernoulli(p)` Boolean vector has odd Hamming weight on a
finset `S`. -/
private theorem sum_pi_coin_parity {n : ℕ} (p : I) (S : Finset (Fin n)) :
    (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
      (if (S.filter fun i ↦ a i = true).card % 2 = 1 then (1 : ℝ) else 0)) =
      (1 - (1 - 2 * (p : ℝ)) ^ S.card) / 2 := by
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert j S hj ih =>
    have hsplit (a : Fin n → Bool) :
        ((insert j S).filter fun i ↦ a i = true).card % 2 =
          ((if a j = true then 1 else 0) + (S.filter fun i ↦ a i = true).card) % 2 := by
      rw [Finset.filter_insert]
      cases haj : a j
      · simp
      · have hnot : j ∉ S.filter (fun i ↦ a i = true) := fun h ↦ hj (Finset.mem_filter.mp h).1
        simp only [ite_true, Finset.card_insert_of_notMem hnot]
        omega
    have hstep (a : Fin n → Bool) :
        (if ((insert j S).filter fun i ↦ a i = true).card % 2 = 1 then (1 : ℝ) else 0) =
          (if a j = true then (1 : ℝ) else 0) *
            (1 - (if (S.filter fun i ↦ a i = true).card % 2 = 1 then (1 : ℝ) else 0)) +
          (1 - (if a j = true then (1 : ℝ) else 0)) *
            (if (S.filter fun i ↦ a i = true).card % 2 = 1 then (1 : ℝ) else 0) := by
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one (S.filter fun i ↦ a i = true).card with hS | hS <;>
        cases a j <;> simp [Nat.add_mod, hS]
    simp_rw [hstep]
    let f (a : Fin n → Bool) : ℝ :=
      if (S.filter fun i ↦ a i = true).card % 2 = 1 then 1 else 0
    have hindep : ∀ (c : Bool → ℝ),
        (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal * (c (a j) * f a)) =
          ((p : ℝ) * c true + (1 - (p : ℝ)) * c false) *
            (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal * f a) := by
      intro c
      have hfactor : ∀ b : Bool,
          (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = b),
            (randomF2RowPMF n p a).toReal * f a) =
            (coin p b).toReal * (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal * f a) := by
        intro b
        have hsum_b : ∀ a : Fin n → Bool,
            f (Function.update a j b) = f a := by
          intro a
          dsimp only [f]
          have hfilt : (S.filter fun i ↦ Function.update a j b i = true) =
              (S.filter fun i ↦ a i = true) := by
            refine Finset.filter_congr fun i hi ↦ ?_
            have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [Function.update_of_ne hij]
          rw [hfilt]
        have hupd_prob : ∀ a : Fin n → Bool,
            (randomF2RowPMF n p (Function.update a j b)).toReal * (coin p (a j)).toReal =
              (randomF2RowPMF n p a).toReal * (coin p b).toReal := by
          intro a
          simp only [randomF2RowPMF, pi_apply]
          rw [← ENNReal.toReal_mul, ← ENNReal.toReal_mul]
          congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          simp only [Function.update_self]
          have hprod : ∏ i ∈ Finset.univ.erase j, coin p (Function.update a j b i) =
              ∏ i ∈ Finset.univ.erase j, coin p (a i) := by
            refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [hprod]
          ring
        have h1 : (coin p b).toReal *
            (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal * f a) =
            ∑ a : Fin n → Bool,
              ((randomF2RowPMF n p (Function.update a j b)).toReal * f (Function.update a j b)) *
                (coin p (a j)).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hsum_b a]
          have hu := hupd_prob a
          calc (coin p b).toReal * ((randomF2RowPMF n p a).toReal * f a)
              = ((randomF2RowPMF n p a).toReal * (coin p b).toReal) * f a := by ring
            _ = ((randomF2RowPMF n p (Function.update a j b)).toReal *
                  (coin p (a j)).toReal) * f a := by rw [hu]
            _ = (randomF2RowPMF n p (Function.update a j b)).toReal * f a *
                  (coin p (a j)).toReal := by ring
        rw [h1]
        have hsplit_all : ∀ g : (Fin n → Bool) → ℝ,
            (∑ a : Fin n → Bool, g a) =
              (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = true), g a) +
              (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = false), g a) := by
          intro g
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun a : Fin n → Bool ↦ a j = true)]
          refine congrArg (_ + ·) (Finset.sum_congr ?_ (fun _ _ ↦ rfl))
          ext a; cases a j <;> simp
        rw [hsplit_all]
        have hbij : ∀ b' : Bool,
            (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = b'),
              (randomF2RowPMF n p (Function.update a j b)).toReal *
                f (Function.update a j b) * (coin p (a j)).toReal) =
            (coin p b').toReal *
              (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = b),
                (randomF2RowPMF n p a).toReal * f a) := by
          intro b'
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun a ↦ Function.update a j b) ?_ ?_ ?_ ?_
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.update_self]
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
            ext i
            by_cases hi : i = j
            · subst hi; rw [ha₁, ha₂]
            · have h := congrFun heq i
              simpa [Function.update_of_ne hi] using h
          · intro a ha
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
            refine ⟨Function.update a j b', ?_, ?_⟩
            · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.update_self]
            · ext i
              by_cases hi : i = j
              · subst hi; simp [ha]
              · simp [Function.update_of_ne hi]
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            rw [ha]
            ring
        rw [hbij true, hbij false, ← add_mul]
        have hcoin_sum : (coin p true).toReal + (coin p false).toReal = 1 := by
          simp [coin_apply_toReal]
        rw [hcoin_sum, one_mul]
      have hsplit_all :
          (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal * (c (a j) * f a)) =
            c true * (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = true),
              (randomF2RowPMF n p a).toReal * f a) +
            c false * (∑ a ∈ Finset.univ.filter (fun a : Fin n → Bool ↦ a j = false),
              (randomF2RowPMF n p a).toReal * f a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n → Bool ↦ a j = true)]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rw [ha]; ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr ?_ fun a ha ↦ ?_
          · ext a; cases a j <;> simp
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have haf : a j = false := by cases h : a j <;> simp_all
            rw [haf]; ring
      rw [hsplit_all, hfactor true, hfactor false]
      simp only [coin_apply_toReal, ite_true, Bool.false_eq_true, ite_false]
      ring
    have hsum1 : (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
        (if a j = true then (1 : ℝ) else 0)) = (p : ℝ) := by
      have h := sum_pi_mul_eval (fun _ : Fin n ↦ coin p) j
        (fun b : Bool ↦ if b = true then (1 : ℝ) else 0)
      unfold randomF2RowPMF
      rw [h]
      simp [coin_apply_toReal]
    have hexpand : (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
        ((if a j = true then (1 : ℝ) else 0) * (1 - f a) +
          (1 - (if a j = true then (1 : ℝ) else 0)) * f a)) =
        (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
          (if a j = true then (1 : ℝ) else 0)) +
        (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
          ((if a j = true then (-1 : ℝ) else 1) * f a)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      cases a j <;> simp
      ring
    rw [hexpand, hsum1, hindep (fun b ↦ if b = true then (-1 : ℝ) else 1), ih,
      Finset.card_insert_of_notMem hj, pow_succ]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    ring

/-- **Exact parity probability for a random `𝔽₂` row**: for `a` with i.i.d. `Bernoulli(p)`
entries and any `z ∈ {0, 1}^n`, `Pr[a · z = 1 (mod 2)] = (1 - (1 - 2p)^|z|) / 2`. -/
theorem prob_f2Dot_true {n : ℕ} (p : I) (z : Fin n → Bool) :
    ((randomF2RowPMF n p).toOuterMeasure {a | f2Dot a z = true}).toReal =
      (1 - (1 - 2 * (p : ℝ)) ^ hammingWeight z) / 2 := by
  have hS : ∀ a : Fin n → Bool,
      (Finset.univ.filter fun i ↦ a i = true ∧ z i = true) =
        (Finset.univ.filter fun i ↦ z i = true).filter (fun i ↦ a i = true) := by
    intro a; ext i; simp [and_comm]
  have h1 : ((randomF2RowPMF n p).toOuterMeasure {a | f2Dot a z = true}).toReal =
      ∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
        (if ((Finset.univ.filter fun i ↦ z i = true).filter fun i ↦ a i = true).card % 2 = 1
          then (1 : ℝ) else 0) := by
    rw [PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum (fun a _ ↦ by
      by_cases h : a ∈ {a | f2Dot a z = true} <;> simp [Set.indicator, h, PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : f2Dot a z = true
    · have hcard : ((Finset.univ.filter fun i ↦ z i = true).filter
          fun i ↦ a i = true).card % 2 = 1 := by
        simpa only [f2Dot, decide_eq_true_eq, hS] using h
      simp [Set.indicator, h, hcard]
    · have hcard : ((Finset.univ.filter fun i ↦ z i = true).filter
          fun i ↦ a i = true).card % 2 ≠ 1 := by
        simpa only [f2Dot, decide_eq_true_eq, hS] using h
      simp [Set.indicator, h, hcard]
  rw [h1, sum_pi_coin_parity p (Finset.univ.filter fun i ↦ z i = true)]
  rfl

/-- Expectation of `|A z|` for a random `N × n` matrix with `Bernoulli(p)` entries. -/
theorem expected_hammingWeight_f2MulVec {N n : ℕ} (p : I) (z : Fin n → Bool) :
    (∑ _i : Fin N, ∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
      (if f2Dot a z = true then (1 : ℝ) else 0)) =
      (N : ℝ) * ((1 - (1 - 2 * (p : ℝ)) ^ hammingWeight z) / 2) := by
  have hrow : (∑ a : Fin n → Bool, (randomF2RowPMF n p a).toReal *
      (if f2Dot a z = true then (1 : ℝ) else 0)) =
      (1 - (1 - 2 * (p : ℝ)) ^ hammingWeight z) / 2 := by
    rw [← prob_f2Dot_true p z, PMF.toOuterMeasure_apply_fintype,
      ENNReal.toReal_sum (fun a _ ↦ by
        by_cases h : f2Dot a z = true <;> simp [Set.indicator, h, PMF.apply_ne_top])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : f2Dot a z = true <;> simp [Set.indicator, h]
  simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The real-cast Hamming weight of `A z` equals the sum of row indicator scores. -/
private theorem hammingWeight_f2MulVec_eq_sum {N n : ℕ} (A : Fin N → Fin n → Bool)
    (z : Fin n → Bool) :
    (hammingWeight (f2MulVec A z) : ℝ) =
      ∑ i : Fin N, if f2Dot (A i) z = true then (1 : ℝ) else 0 := by
  unfold hammingWeight f2MulVec
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : f2Dot (A i) z = true <;> simp [h]

/-! ### Case 1 counterexample at `d = 1` with literal `p = 1 / (2 * d)` -/

/-- **Counterexample to the literal `p = 1 / (2 * d)` parameter of Lemma 2 at `d = 1`**:
When `d = 1` and each entry of `A` is `1` with probability `p = 1 / (2 * d) = 1 / 2`, every
nonzero vector `z ∈ {0, 1}^n` has `Pr[(Az)_i = 1] = 1 / 2` identically, regardless of `|z|`.
Consequently, for `n = 2` and `ε = 1`, no thresholds `δ₁ < δ₂` independent of `N` can satisfy
both concentration bounds of Lemma 2 for all `N` and `η > 0`. -/
theorem lemma2_literal_counterexample_d_eq_one :
    let pHalf : I := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
    (∀ {n : ℕ} (z : Fin n → Bool), 0 < hammingWeight z →
      ((randomF2RowPMF n pHalf).toOuterMeasure {a | f2Dot a z = true}).toReal = 1 / 2) ∧
    ¬ ∃ (δ₁ δ₂ : ℝ), δ₁ < δ₂ ∧
      ∀ (N : ℕ) (η : ℝ), 0 < η →
        (∀ z : Fin 2 → Bool, hammingWeight z ≤ 1 →
          ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
            {A | (N : ℝ) * δ₁ + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z) : ℝ)}).toReal ≤
              Real.exp (-2 * (N : ℝ) * η ^ 2)) ∧
        (∀ z : Fin 2 → Bool, 2 ≤ hammingWeight z →
          ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
            {A | (hammingWeight (f2MulVec A z) : ℝ) ≤ (N : ℝ) * δ₂ - (N : ℝ) * η}).toReal ≤
              Real.exp (-2 * (N : ℝ) * η ^ 2)) := by
  intro pHalf
  have hprob : ∀ {n : ℕ} (z : Fin n → Bool), 0 < hammingWeight z →
      ((randomF2RowPMF n pHalf).toOuterMeasure {a | f2Dot a z = true}).toReal = 1 / 2 := by
    intro n z hz
    rw [prob_f2Dot_true]
    have h0 : (1 - 2 * (pHalf : ℝ)) = 0 := by norm_num [pHalf]
    rw [h0, zero_pow (Nat.ne_of_gt hz)]
    norm_num
  refine ⟨hprob, ?_⟩
  rintro ⟨δ₁, δ₂, hlt, hbound⟩
  let z₁ : Fin 2 → Bool := fun i ↦ decide (i.val = 0)
  let z₂ : Fin 2 → Bool := fun _ ↦ true
  have hw₁ : hammingWeight z₁ = 1 := by decide
  have hw₂ : hammingWeight z₂ = 2 := by decide
  have hmean (N : ℕ) (z : Fin 2 → Bool) (hz : 0 < hammingWeight z) :
      (∑ _i : Fin N, ∑ a : Fin 2 → Bool, (randomF2RowPMF 2 pHalf a).toReal *
        (if f2Dot a z = true then (1 : ℝ) else 0)) = (N : ℝ) * (1 / 2) := by
    rw [expected_hammingWeight_f2MulVec]
    have h0 : (1 - 2 * (pHalf : ℝ)) = 0 := by norm_num [pHalf]
    rw [h0, zero_pow (Nat.ne_of_gt hz)]
    ring
  have hcontra : ∀ (γ : ℝ), 0 < γ →
      ∃ N : ℕ, 2 * Real.exp (-2 * (N : ℝ) * γ ^ 2) < 1 := by
    intro γ hγ
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / (2 * γ ^ 2))
    refine ⟨N, ?_⟩
    have hlog : Real.log 2 < 2 * (N : ℝ) * γ ^ 2 := by
      have hpos : (0 : ℝ) < 2 * γ ^ 2 := by positivity
      have h1 := (div_lt_iff₀ hpos).mp hN
      linarith
    have hexp : Real.exp (-2 * (N : ℝ) * γ ^ 2) < (2 : ℝ)⁻¹ := by
      calc Real.exp (-2 * (N : ℝ) * γ ^ 2)
          < Real.exp (-Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
        _ = (Real.exp (Real.log 2))⁻¹ := Real.exp_neg _
        _ = (2 : ℝ)⁻¹ := by rw [Real.exp_log (by norm_num)]
    linarith
  have hcover_gen : ∀ (N : ℕ) (E₁ E₂ : Set (Fin N → Fin 2 → Bool)),
      Set.univ ⊆ E₁ ∪ E₂ →
      (1 : ℝ) ≤ ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure E₁).toReal +
        ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure E₂).toReal := by
    intro N E₁ E₂ hunion
    let μ := randomF2MatrixPMF N 2 pHalf
    have huniv : μ.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_fintype]
      simpa only [Set.indicator_univ, tsum_fintype] using μ.tsum_coe
    have h1 : (1 : ENNReal) ≤ μ.toOuterMeasure E₁ + μ.toOuterMeasure E₂ := by
      calc (1 : ENNReal) = μ.toOuterMeasure Set.univ := huniv.symm
        _ ≤ μ.toOuterMeasure (E₁ ∪ E₂) := μ.toOuterMeasure.mono hunion
        _ ≤ μ.toOuterMeasure E₁ + μ.toOuterMeasure E₂ := MeasureTheory.measure_union_le E₁ E₂
    have h2 := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top μ E₁, toOuterMeasure_ne_top μ E₂⟩) h1
    rw [ENNReal.toReal_one,
      ENNReal.toReal_add (toOuterMeasure_ne_top μ E₁) (toOuterMeasure_ne_top μ E₂)] at h2
    exact h2
  by_cases hhalf : δ₁ < 1 / 2
  · let η : ℝ := (1 / 2 - δ₁) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    obtain ⟨N, hN⟩ := hcontra η hη
    have hU := (hbound N η hη).1 z₁ (by omega)
    have hL := pi_sum_le_mean_sub_card_mul (fun _ : Fin N ↦ randomF2RowPMF 2 pHalf)
      (fun _ a ↦ if f2Dot a z₁ = true then (1 : ℝ) else 0)
      (fun _ a _ ↦ by split_ifs <;> norm_num) hη.le
    rw [hmean N z₁ (by omega), Fintype.card_fin] at hL
    have hcover : (1 : ℝ) ≤
        ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
          {A | (N : ℝ) * δ₁ + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z₁) : ℝ)}).toReal +
        ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
          {A | (hammingWeight (f2MulVec A z₁) : ℝ) ≤ (N : ℝ) * (1 / 2) - (N : ℝ) * η}).toReal :=
      hcover_gen N _ _ fun A _ ↦ by
        by_cases hA : (N : ℝ) * δ₁ + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z₁) : ℝ)
        · exact Or.inl hA
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq]
          have hgap : (N : ℝ) * δ₁ + (N : ℝ) * η = (N : ℝ) * (1 / 2) - (N : ℝ) * η := by
            dsimp only [η]; ring
          linarith
    have hL' : ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
        {A | (hammingWeight (f2MulVec A z₁) : ℝ) ≤ (N : ℝ) * (1 / 2) - (N : ℝ) * η}).toReal ≤
        Real.exp (-2 * (N : ℝ) * η ^ 2) := by
      have heq : {A : Fin N → Fin 2 → Bool |
          (hammingWeight (f2MulVec A z₁) : ℝ) ≤ (N : ℝ) * (1 / 2) - (N : ℝ) * η} =
        {A : Fin N → Fin 2 → Bool |
          (∑ i : Fin N, if f2Dot (A i) z₁ = true then (1 : ℝ) else 0) ≤
            (N : ℝ) * (1 / 2) - (N : ℝ) * η} := by
        ext A; simp only [Set.mem_ofPred_eq, hammingWeight_f2MulVec_eq_sum]
      rw [heq]
      exact hL
    linarith
  · push Not at hhalf
    let η : ℝ := (δ₂ - 1 / 2) / 2
    have hη : 0 < η := by dsimp only [η]; linarith
    obtain ⟨N, hN⟩ := hcontra η hη
    have hL := (hbound N η hη).2 z₂ (by omega)
    have hU := pi_sum_ge_mean_add_card_mul (fun _ : Fin N ↦ randomF2RowPMF 2 pHalf)
      (fun _ a ↦ if f2Dot a z₂ = true then (1 : ℝ) else 0)
      (fun _ a _ ↦ by split_ifs <;> norm_num) hη.le
    rw [hmean N z₂ (by omega), Fintype.card_fin] at hU
    have hcover : (1 : ℝ) ≤
        ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
          {A | (hammingWeight (f2MulVec A z₂) : ℝ) ≤ (N : ℝ) * δ₂ - (N : ℝ) * η}).toReal +
        ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
          {A | (N : ℝ) * (1 / 2) + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z₂) : ℝ)}).toReal :=
      hcover_gen N _ _ fun A _ ↦ by
        by_cases hA : (hammingWeight (f2MulVec A z₂) : ℝ) ≤ (N : ℝ) * δ₂ - (N : ℝ) * η
        · exact Or.inl hA
        · refine Or.inr ?_
          simp only [Set.mem_ofPred_eq]
          have hgap : (N : ℝ) * δ₂ - (N : ℝ) * η = (N : ℝ) * (1 / 2) + (N : ℝ) * η := by
            dsimp only [η]; ring
          linarith
    have hU' : ((randomF2MatrixPMF N 2 pHalf).toOuterMeasure
        {A | (N : ℝ) * (1 / 2) + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z₂) : ℝ)}).toReal ≤
        Real.exp (-2 * (N : ℝ) * η ^ 2) := by
      have heq : {A : Fin N → Fin 2 → Bool |
          (N : ℝ) * (1 / 2) + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z₂) : ℝ)} =
        {A : Fin N → Fin 2 → Bool |
          (N : ℝ) * (1 / 2) + (N : ℝ) * η ≤
            ∑ i : Fin N, if f2Dot (A i) z₂ = true then (1 : ℝ) else 0} := by
        ext A; simp only [Set.mem_ofPred_eq, hammingWeight_f2MulVec_eq_sum]
      rw [heq]
      exact hU
    linarith

/-! ### Repaired Lemma 2 (`p = 1 / (4 * d)` for all `d ≥ 1`) -/

/-- Entry probability `p = 1 / (4 * d) ∈ [0, 1]` for `d ≥ 1`, yielding
`1 - 2 * p = 1 - 1 / (2 * d)`. -/
noncomputable def sparseProb (d : ℝ) (hd : 1 ≤ d) : I :=
  ⟨1 / (4 * d), by positivity, by
    rw [div_le_one (by linarith)]
    linarith⟩

/-- Lower threshold `δ₁(d) = (1 - (1 - 1 / (2 * d)) ^ d) / 2` from the proof of Lemma 2. -/
noncomputable def sparseDelta1 (d : ℝ) : ℝ :=
  (1 - (1 - 1 / (2 * d)) ^ d) / 2

/-- Upper threshold `δ₂(d, ε) = (1 - (1 - 1 / (2 * d)) ^ ((1 + ε) * d)) / 2` from the proof of
Lemma 2. -/
noncomputable def sparseDelta2 (d ε : ℝ) : ℝ :=
  (1 - (1 - 1 / (2 * d)) ^ ((1 + ε) * d)) / 2

/-- Elementary inequality `1 / 2 ≤ (1 - 1 / (2 * d)) ^ d` for all real `d ≥ 1`. -/
private theorem half_le_one_sub_inv_two_mul_rpow {d : ℝ} (hd : 1 ≤ d) :
    (1 : ℝ) / 2 ≤ (1 - 1 / (2 * d)) ^ d := by
  have hd_pos : 0 < d := by linarith
  have hbase_nonneg : 0 ≤ 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hbern := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hd hbase_nonneg zero_le_one
  rw [Real.one_rpow, Real.one_rpow, mul_one] at hbern
  have hval : 1 + d * (1 - 1 / (2 * d) - 1) = 1 / 2 := by
    field_simp
    ring
  linarith

/-- Elementary inequality `(1 - 1 / (2 * d)) ^ (ε * d) ≤ exp (-ε / 2)` for `d ≥ 1` and `ε ≥ 0`. -/
private theorem one_sub_inv_two_mul_rpow_le_exp {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 ≤ ε) :
    (1 - 1 / (2 * d)) ^ (ε * d) ≤ Real.exp (-ε / 2) := by
  have hd_pos : 0 < d := by linarith
  have hbase_pos : 0 < 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hle : 1 - 1 / (2 * d) ≤ Real.exp (-(1 / (2 * d))) := by
    have := Real.add_one_le_exp (-(1 / (2 * d)))
    linarith
  calc (1 - 1 / (2 * d)) ^ (ε * d)
      ≤ (Real.exp (-(1 / (2 * d)))) ^ (ε * d) :=
        Real.rpow_le_rpow hbase_pos.le hle (by positivity)
    _ = Real.exp (-(1 / (2 * d)) * (ε * d)) := (Real.exp_mul _ _).symm
    _ = Real.exp (-ε / 2) := by
        congr 1
        field_simp

/-- Strict separation `δ₁(d) < δ₂(d, ε)` for all `d ≥ 1` and `ε > 0`. -/
theorem sparseDelta1_lt_sparseDelta2 {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) :
    sparseDelta1 d < sparseDelta2 d ε := by
  unfold sparseDelta1 sparseDelta2
  have hbase_pos : 0 < 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hbase_lt : 1 - 1 / (2 * d) < 1 := by
    have : 0 < 1 / (2 * d) := by positivity
    linarith
  have hexp : d < (1 + ε) * d := by nlinarith
  have hrpow := Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hexp
  linarith

/-- Explicit uniform lower bound `ε / 16 ≤ δ₂(d, ε) - δ₁(d)` for all `d ≥ 1` and `0 < ε ≤ 1`. -/
theorem sparseDelta_gap_lower {d ε : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ε / 16 ≤ sparseDelta2 d ε - sparseDelta1 d := by
  unfold sparseDelta1 sparseDelta2
  have hbase_pos : 0 < 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hfactor : (1 - (1 - 1 / (2 * d)) ^ ((1 + ε) * d)) / 2 -
      (1 - (1 - 1 / (2 * d)) ^ d) / 2 =
      (1 / 2) * (1 - 1 / (2 * d)) ^ d * (1 - (1 - 1 / (2 * d)) ^ (ε * d)) := by
    have hadd : (1 + ε) * d = d + ε * d := by ring
    rw [hadd, Real.rpow_add hbase_pos]
    ring
  rw [hfactor]
  have h1 : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * d)) ^ d := half_le_one_sub_inv_two_mul_rpow hd
  have h2 : (1 - 1 / (2 * d)) ^ (ε * d) ≤ Real.exp (-ε / 2) :=
    one_sub_inv_two_mul_rpow_le_exp hd hε0.le
  have h3 : Real.exp (-ε / 2) ≤ 1 - ε / 4 := by
    have hexp : 1 + ε / 2 ≤ Real.exp (ε / 2) := by linarith [Real.add_one_le_exp (ε / 2)]
    have hinv : Real.exp (-ε / 2) ≤ (1 + ε / 2)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) (by linarith)]
      have : (Real.exp (-ε / 2))⁻¹ = Real.exp (ε / 2) := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [this]
      exact hexp
    have hrat : (1 + ε / 2)⁻¹ ≤ 1 - ε / 4 := by
      rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h4 : ε / 4 ≤ 1 - (1 - 1 / (2 * d)) ^ (ε * d) := by linarith
  nlinarith

/-- Explicit uniform upper bound `δ₂(d, ε) - δ₁(d) ≤ ε / 2` for all `d ≥ 1` and `0 < ε`. -/
theorem sparseDelta_gap_upper {d ε : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) :
    sparseDelta2 d ε - sparseDelta1 d ≤ ε / 2 := by
  unfold sparseDelta1 sparseDelta2
  have hbase_pos : 0 < 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hbase_le : 1 - 1 / (2 * d) ≤ 1 := by
    have : 0 ≤ 1 / (2 * d) := by positivity
    linarith
  have hfactor : (1 - (1 - 1 / (2 * d)) ^ ((1 + ε) * d)) / 2 -
      (1 - (1 - 1 / (2 * d)) ^ d) / 2 =
      (1 / 2) * (1 - 1 / (2 * d)) ^ d * (1 - (1 - 1 / (2 * d)) ^ (ε * d)) := by
    have hadd : (1 + ε) * d = d + ε * d := by ring
    rw [hadd, Real.rpow_add hbase_pos]
    ring
  rw [hfactor]
  have h1 : (1 - 1 / (2 * d)) ^ d ≤ 1 := Real.rpow_le_one hbase_pos.le hbase_le (by linarith)
  have h2 : (1 : ℝ) / 2 ≤ (1 - 1 / (2 * d)) ^ d := half_le_one_sub_inv_two_mul_rpow hd
  have h3 : (1 / 2 : ℝ) ^ ε ≤ (1 - 1 / (2 * d)) ^ (ε * d) := by
    rw [mul_comm ε d, Real.rpow_mul hbase_pos.le]
    exact Real.rpow_le_rpow (by norm_num) h2 hε0.le
  have h4 : 1 - ε ≤ (1 / 2 : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hlog : -1 ≤ Real.log (1 / 2) := by
      have : Real.exp (-1) ≤ (1 : ℝ) / 2 := by
        rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc (-1 : ℝ) = Real.log (Real.exp (-1)) := (Real.log_exp _).symm
        _ ≤ Real.log (1 / 2) := Real.log_le_log (Real.exp_pos _) this
    have hexp := Real.add_one_le_exp (Real.log (1 / 2) * ε)
    nlinarith
  have h5 : 1 - (1 - 1 / (2 * d)) ^ (ε * d) ≤ ε := by linarith
  have h6 : 0 ≤ 1 - (1 - 1 / (2 * d)) ^ (ε * d) := by
    have : (1 - 1 / (2 * d)) ^ (ε * d) ≤ 1 :=
      Real.rpow_le_one hbase_pos.le hbase_le (by positivity)
    linarith
  nlinarith

/-- Generic Hoeffding upper-tail bound for `hammingWeight (f2MulVec A z)` when the per-row parity
probability is at most `μ`. -/
private theorem f2MulVec_weight_upper_tail {N n : ℕ} (p : I) (z : Fin n → Bool) {μ η : ℝ}
    (hη : 0 ≤ η) (hmean : (1 - (1 - 2 * (p : ℝ)) ^ hammingWeight z) / 2 ≤ μ) :
    ((randomF2MatrixPMF N n p).toOuterMeasure
      {A | (N : ℝ) * μ + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z) : ℝ)}).toReal ≤
      Real.exp (-2 * (N : ℝ) * η ^ 2) := by
  have hhoeff := pi_sum_ge_mean_add_card_mul (fun _ : Fin N ↦ randomF2RowPMF n p)
    (fun _ a ↦ if f2Dot a z = true then (1 : ℝ) else 0)
    (fun _ a _ ↦ by split_ifs <;> norm_num) hη
  rw [expected_hammingWeight_f2MulVec, Fintype.card_fin] at hhoeff
  refine le_trans ?_ hhoeff
  apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
  apply (randomF2MatrixPMF N n p).toOuterMeasure.mono
  intro A hA
  simp only [Set.mem_ofPred_eq] at hA ⊢
  rw [← hammingWeight_f2MulVec_eq_sum]
  have hmul := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg N)
  linarith

/-- Generic Hoeffding lower-tail bound for `hammingWeight (f2MulVec A z)` when the per-row parity
probability is at least `μ`. -/
private theorem f2MulVec_weight_lower_tail {N n : ℕ} (p : I) (z : Fin n → Bool) {μ η : ℝ}
    (hη : 0 ≤ η) (hmean : μ ≤ (1 - (1 - 2 * (p : ℝ)) ^ hammingWeight z) / 2) :
    ((randomF2MatrixPMF N n p).toOuterMeasure
      {A | (hammingWeight (f2MulVec A z) : ℝ) ≤ (N : ℝ) * μ - (N : ℝ) * η}).toReal ≤
      Real.exp (-2 * (N : ℝ) * η ^ 2) := by
  have hhoeff := pi_sum_le_mean_sub_card_mul (fun _ : Fin N ↦ randomF2RowPMF n p)
    (fun _ a ↦ if f2Dot a z = true then (1 : ℝ) else 0)
    (fun _ a _ ↦ by split_ifs <;> norm_num) hη
  rw [expected_hammingWeight_f2MulVec, Fintype.card_fin] at hhoeff
  refine le_trans ?_ hhoeff
  apply ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
  apply (randomF2MatrixPMF N n p).toOuterMeasure.mono
  intro A hA
  simp only [Set.mem_ofPred_eq] at hA ⊢
  rw [← hammingWeight_f2MulVec_eq_sum]
  have hmul := mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg N)
  linarith

/-- **Repaired Lemma 2 (upper tail, `|z| ≤ d`)**: with entry probability `p = 1 / (4 * d)`
(`d ≥ 1`), for any `z ∈ {0, 1}^n` with `|z| ≤ d` and any `η ≥ 0`,
`Pr_A[|A z| ≥ N * δ₁ + N * η] ≤ exp (-2 * N * η²)`. -/
theorem lemma2_upper_tail {N n : ℕ} {d η : ℝ} (hd : 1 ≤ d) (hη : 0 ≤ η)
    (z : Fin n → Bool) (hz : (hammingWeight z : ℝ) ≤ d) :
    ((randomF2MatrixPMF N n (sparseProb d hd)).toOuterMeasure
      {A | (N : ℝ) * sparseDelta1 d + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z) : ℝ)}).toReal ≤
      Real.exp (-2 * (N : ℝ) * η ^ 2) := by
  have hbase_pos : 0 < 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbase_le : 1 - 1 / (2 * d) ≤ 1 := by
    have : 0 ≤ 1 / (2 * d) := by positivity
    linarith
  have hmean_le : (1 - (1 - 2 * (sparseProb d hd : ℝ)) ^ hammingWeight z) / 2 ≤
      sparseDelta1 d := by
    unfold sparseDelta1 sparseProb
    have h2p : 1 - 2 * (1 / (4 * d)) = 1 - 1 / (2 * d) := by field_simp; ring
    rw [h2p, ← Real.rpow_natCast]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hz
    linarith
  exact f2MulVec_weight_upper_tail (sparseProb d hd) z hη hmean_le

/-- **Repaired Lemma 2 (lower tail, `|z| ≥ (1 + ε) * d`)**: with entry probability
`p = 1 / (4 * d)` (`d ≥ 1`), for any `z ∈ {0, 1}^n` with `|z| ≥ (1 + ε) * d` and any `η ≥ 0`,
`Pr_A[|A z| ≤ N * δ₂ - N * η] ≤ exp (-2 * N * η²)`. -/
theorem lemma2_lower_tail {N n : ℕ} {d ε η : ℝ} (hd : 1 ≤ d) (hη : 0 ≤ η)
    (z : Fin n → Bool) (hz : (1 + ε) * d ≤ (hammingWeight z : ℝ)) :
    ((randomF2MatrixPMF N n (sparseProb d hd)).toOuterMeasure
      {A | (hammingWeight (f2MulVec A z) : ℝ) ≤ (N : ℝ) * sparseDelta2 d ε - (N : ℝ) * η}).toReal ≤
      Real.exp (-2 * (N : ℝ) * η ^ 2) := by
  have hbase_pos : 0 < 1 - 1 / (2 * d) := by
    have : 1 / (2 * d) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hbase_le : 1 - 1 / (2 * d) ≤ 1 := by
    have : 0 ≤ 1 / (2 * d) := by positivity
    linarith
  have hmean_ge : sparseDelta2 d ε ≤
      (1 - (1 - 2 * (sparseProb d hd : ℝ)) ^ hammingWeight z) / 2 := by
    unfold sparseDelta2 sparseProb
    have h2p : 1 - 2 * (1 / (4 * d)) = 1 - 1 / (2 * d) := by field_simp; ring
    rw [h2p, ← Real.rpow_natCast]
    have hpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le hz
    linarith
  exact f2MulVec_weight_lower_tail (sparseProb d hd) z hη hmean_ge

/-- Finite union bound for `PMF.toOuterMeasure`. -/
private theorem toOuterMeasure_biUnion_finset_le {α β : Type*}
    (μ : PMF β) (s : Finset α) (f : α → Set β) :
    μ.toOuterMeasure (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.toOuterMeasure (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hset : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y; simp
    rw [hset]
    exact (MeasureTheory.measure_union_le (f a) _).trans (add_le_add_right ih _)

/-- Union-bound existence of a fixed deterministic `N × n` Boolean matrix `A` separating all
vectors `z ∈ Z` with `|z| ≤ d` from those with `|z| ≥ (1 + ε) * d`, whenever
`2 * |Z| * exp(-2 * N * η²) < 1`. -/
theorem exists_sparseF2Matrix_finset {N n : ℕ} {d ε η : ℝ} (hd : 1 ≤ d) (hη : 0 ≤ η)
    (Z : Finset (Fin n → Bool))
    (hN : 2 * (Z.card : ℝ) * Real.exp (-2 * (N : ℝ) * η ^ 2) < 1) :
    ∃ A : Fin N → Fin n → Bool, ∀ z ∈ Z,
      ((hammingWeight z : ℝ) ≤ d →
        (hammingWeight (f2MulVec A z) : ℝ) < (N : ℝ) * sparseDelta1 d + (N : ℝ) * η) ∧
      ((1 + ε) * d ≤ (hammingWeight z : ℝ) →
        (N : ℝ) * sparseDelta2 d ε - (N : ℝ) * η < (hammingWeight (f2MulVec A z) : ℝ)) := by
  let μ := randomF2MatrixPMF N n (sparseProb d hd)
  let badLow (z : Fin n → Bool) : Set (Fin N → Fin n → Bool) :=
    if (hammingWeight z : ℝ) ≤ d then
      {A | (N : ℝ) * sparseDelta1 d + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z) : ℝ)}
    else ∅
  let badHigh (z : Fin n → Bool) : Set (Fin N → Fin n → Bool) :=
    if (1 + ε) * d ≤ (hammingWeight z : ℝ) then
      {A | (hammingWeight (f2MulVec A z) : ℝ) ≤ (N : ℝ) * sparseDelta2 d ε - (N : ℝ) * η}
    else ∅
  let bad : Set (Fin N → Fin n → Bool) := ⋃ z ∈ Z, (badLow z ∪ badHigh z)
  have hbad_le : (μ.toOuterMeasure bad).toReal ≤
      2 * (Z.card : ℝ) * Real.exp (-2 * (N : ℝ) * η ^ 2) := by
    have hsub : μ.toOuterMeasure bad ≤
        ∑ z ∈ Z, (μ.toOuterMeasure (badLow z) + μ.toOuterMeasure (badHigh z)) := by
      refine le_trans (toOuterMeasure_biUnion_finset_le μ Z _) ?_
      exact Finset.sum_le_sum fun z _ ↦ MeasureTheory.measure_union_le (badLow z) (badHigh z)
    have htop : (∑ z ∈ Z, (μ.toOuterMeasure (badLow z) + μ.toOuterMeasure (badHigh z))) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun z _ ↦
        ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩
    have hreal := ENNReal.toReal_mono htop hsub
    rw [ENNReal.toReal_sum (fun z _ ↦
      ENNReal.add_ne_top.mpr ⟨toOuterMeasure_ne_top _ _, toOuterMeasure_ne_top _ _⟩)]
      at hreal
    refine hreal.trans ?_
    have hterm : ∀ z ∈ Z,
        (μ.toOuterMeasure (badLow z) + μ.toOuterMeasure (badHigh z)).toReal ≤
          2 * Real.exp (-2 * (N : ℝ) * η ^ 2) := by
      intro z _
      rw [ENNReal.toReal_add (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)]
      have h1 : (μ.toOuterMeasure (badLow z)).toReal ≤ Real.exp (-2 * (N : ℝ) * η ^ 2) := by
        dsimp only [badLow]
        split_ifs with h
        · exact lemma2_upper_tail hd hη z h
        · simp [Real.exp_nonneg]
      have h2 : (μ.toOuterMeasure (badHigh z)).toReal ≤ Real.exp (-2 * (N : ℝ) * η ^ 2) := by
        dsimp only [badHigh]
        split_ifs with h
        · exact lemma2_lower_tail hd hη z h
        · simp [Real.exp_nonneg]
      linarith
    calc ∑ z ∈ Z, (μ.toOuterMeasure (badLow z) + μ.toOuterMeasure (badHigh z)).toReal
        ≤ ∑ _z ∈ Z, (2 * Real.exp (-2 * (N : ℝ) * η ^ 2)) := Finset.sum_le_sum hterm
      _ = 2 * (Z.card : ℝ) * Real.exp (-2 * (N : ℝ) * η ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbad_lt : μ.toOuterMeasure bad < 1 := by
    have h1 : (μ.toOuterMeasure bad).toReal < 1 := hbad_le.trans_lt hN
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_toReal (toOuterMeasure_ne_top μ bad)]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr h1
  have hne : bad ≠ Set.univ := by
    intro h
    have huniv : μ.toOuterMeasure Set.univ = 1 := by
      rw [PMF.toOuterMeasure_apply_fintype]
      simpa only [Set.indicator_univ, tsum_fintype] using μ.tsum_coe
    rw [h, huniv] at hbad_lt
    exact lt_irrefl _ hbad_lt
  have hex : ∃ A, A ∉ bad := by
    by_contra hall
    push Not at hall
    exact hne (Set.eq_univ_of_forall hall)
  obtain ⟨A, hA⟩ := hex
  refine ⟨A, fun z hz ↦ ?_⟩
  have hnot : A ∉ badLow z ∧ A ∉ badHigh z := by
    have hmem : A ∉ badLow z ∪ badHigh z := fun h ↦ hA (Set.mem_biUnion hz h)
    exact ⟨fun h ↦ hmem (Or.inl h), fun h ↦ hmem (Or.inr h)⟩
  refine ⟨fun hlow ↦ ?_, fun hhigh ↦ ?_⟩
  · have h1 : A ∉ {A | (N : ℝ) * sparseDelta1 d + (N : ℝ) * η ≤
        (hammingWeight (f2MulVec A z) : ℝ)} := by
      simpa only [badLow, hlow, ite_true] using hnot.1
    exact lt_of_not_ge h1
  · have h2 : A ∉ {A | (hammingWeight (f2MulVec A z) : ℝ) ≤
        (N : ℝ) * sparseDelta2 d ε - (N : ℝ) * η} := by
      simpa only [badHigh, hhigh, ite_true] using hnot.2
    exact lt_of_not_ge h2

/-- **Existence of a fixed sparse linear code (Lemma 2 consequence)**: for `d ≥ 1`, `0 < ε`,
and `N = ⌈((n + 1) * log 2 + 1) / (2 * (ε / 64)²)⌉₊` (so `N = Θ(n / ε²)`), there exists a
fixed `N × n` matrix `A` over `𝔽₂` separating all `z ∈ {0, 1}^n` with `|z| ≤ d` from all `z`
with `|z| ≥ (1 + ε) * d`. -/
theorem exists_sparseF2Matrix (n : ℕ) {d ε : ℝ} (hd : 1 ≤ d) (hε0 : 0 < ε) :
    let N : ℕ := Nat.ceil ((((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2))
    0 < N ∧
    ∃ A : Fin N → Fin n → Bool, ∀ z : Fin n → Bool,
      ((hammingWeight z : ℝ) ≤ d →
        (hammingWeight (f2MulVec A z) : ℝ) ≤
          (N : ℝ) * (sparseDelta1 d + ε / 64)) ∧
      ((1 + ε) * d ≤ (hammingWeight z : ℝ) →
        (N : ℝ) * (sparseDelta2 d ε - ε / 64) ≤
          (hammingWeight (f2MulVec A z) : ℝ)) := by
  intro N
  have hη : 0 < ε / 64 := by linarith
  have hnum_pos : 0 < ((n : ℝ) + 1) * Real.log 2 + 1 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hN_ge : (((n : ℝ) + 1) * Real.log 2 + 1) / (2 * (ε / 64) ^ 2) ≤ (N : ℝ) :=
    Nat.le_ceil _
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hN_ge
    exact Nat.cast_pos.mp this
  refine ⟨hN_pos, ?_⟩
  have hN_cond : 2 * ((Finset.univ : Finset (Fin n → Bool)).card : ℝ) *
      Real.exp (-2 * (N : ℝ) * (ε / 64) ^ 2) < 1 := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hmul : ((n : ℝ) + 1) * Real.log 2 + 1 ≤ 2 * (N : ℝ) * (ε / 64) ^ 2 := by
      have hden : 0 < 2 * (ε / 64) ^ 2 := by positivity
      have := (div_le_iff₀ hden).mp hN_ge
      linarith
    have hpow : (2 : ℝ) * ((2 ^ n : ℕ) : ℝ) = Real.exp (((n : ℝ) + 1) * Real.log 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_succ', ← Real.rpow_natCast,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      push_cast
      ring
    rw [hpow, ← Real.exp_add]
    calc Real.exp (((n : ℝ) + 1) * Real.log 2 + -2 * (N : ℝ) * (ε / 64) ^ 2)
        ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      _ = 1 := Real.exp_zero
  obtain ⟨A, hA⟩ := exists_sparseF2Matrix_finset (ε := ε) hd hη.le Finset.univ hN_cond
  refine ⟨A, fun z ↦ ?_⟩
  have hz := hA z (Finset.mem_univ z)
  exact ⟨fun h ↦ by linarith [hz.1 h], fun h ↦ by linarith [hz.2 h]⟩

/-- **Companion for literal `p = 1 / (2 * d)` when `d ≥ 2`**: on the strictly larger domain
`d ≥ 2`, the literal probability `p = 1 / (2 * d)` has `1 - 2p = 1 - 1 / d ∈ [1 / 2, 1)`, so
the separation thresholds `(1 - (1 - 1 / d) ^ d) / 2 < (1 - (1 - 1 / d) ^ ((1 + ε) * d)) / 2`
satisfy both concentration bounds of Lemma 2. -/
theorem lemma2_literal_prob_d_ge_two {N n : ℕ} {d ε η : ℝ} (hd : 2 ≤ d) (hε : 0 < ε)
    (hη : 0 ≤ η) :
    let pLit : I := ⟨1 / (2 * d), by positivity, by rw [div_le_one (by linarith)]; linarith⟩
    let δ₁ : ℝ := (1 - (1 - 1 / d) ^ d) / 2
    let δ₂ : ℝ := (1 - (1 - 1 / d) ^ ((1 + ε) * d)) / 2
    δ₁ < δ₂ ∧
    (∀ z : Fin n → Bool, (hammingWeight z : ℝ) ≤ d →
      ((randomF2MatrixPMF N n pLit).toOuterMeasure
        {A | (N : ℝ) * δ₁ + (N : ℝ) * η ≤ (hammingWeight (f2MulVec A z) : ℝ)}).toReal ≤
        Real.exp (-2 * (N : ℝ) * η ^ 2)) ∧
    (∀ z : Fin n → Bool, (1 + ε) * d ≤ (hammingWeight z : ℝ) →
      ((randomF2MatrixPMF N n pLit).toOuterMeasure
        {A | (hammingWeight (f2MulVec A z) : ℝ) ≤ (N : ℝ) * δ₂ - (N : ℝ) * η}).toReal ≤
        Real.exp (-2 * (N : ℝ) * η ^ 2)) := by
  intro pLit δ₁ δ₂
  have hbase_pos : 0 < 1 - 1 / d := by
    have : 1 / d ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hbase_lt : 1 - 1 / d < 1 := by
    have : 0 < 1 / d := by positivity
    linarith
  have h2p : 1 - 2 * (pLit : ℝ) = 1 - 1 / d := by
    dsimp only [pLit]; field_simp
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [δ₁, δ₂]
    have hpow := Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt
      (by nlinarith : d < (1 + ε) * d)
    linarith
  · intro z hz
    have hmean_le : (1 - (1 - 2 * (pLit : ℝ)) ^ hammingWeight z) / 2 ≤ δ₁ := by
      rw [h2p, ← Real.rpow_natCast]
      have hpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt.le hz
      dsimp only [δ₁]; linarith
    exact f2MulVec_weight_upper_tail pLit z hη hmean_le
  · intro z hz
    have hmean_ge : δ₂ ≤ (1 - (1 - 2 * (pLit : ℝ)) ^ hammingWeight z) / 2 := by
      rw [h2p, ← Real.rpow_natCast]
      have hpow := Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_lt.le hz
      dsimp only [δ₂]; linarith
    exact f2MulVec_weight_lower_tail pLit z hη hmean_ge

end Papers.arxiv_1810_12808
