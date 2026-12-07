module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Seddik, "Index, Prime Ideal
   Factorization in simplest Quartic Fields and counting their discriminants", arXiv:1801.02232v2
   (2018-01-07), https://arxiv.org/abs/1801.02232. Original paper copyright (c) 2018 Mohammed
   Seddik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_1801_02232.PrimeFactorizationOdd
public import Papers.arxiv_1801_02232.PrimeFactorizationTwo
public import Papers.arxiv_1801_02232.QuadraticSieve

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Parameter Injectivity, Discriminant Counting, and Asymptotics for Simplest Quartic Fields

This module proves the field-counting theorems (Theorem 2.2, the Corollary on
$N(x) = N(x, 1) + N(x, 2)$, and the refutation of the source paper's literal leading constants
in Theorem 2.2, Part 2 and Corollary) for Mohammed Seddik, *Index, Prime Ideal
Factorization in simplest Quartic Fields and counting their discriminants* (`arXiv:1801.02232v2`),
together with concrete intended-domain inhabitation witnesses covering all parameter branches.

## Main declarations

- **Parameter symmetry, subfield discriminant/index, and injectivity
  (`namespace Papers.arxiv_1801_02232`)**:
  - `adjoin_neg_ratPoly_eq_simplestQuarticSubfield`: the signed-parameter remark (§1.3) showing
    that $P_{-m}(X) = X^4 + m X^3 - 6 X^2 - m X + 1$ defines the same canonical complex subfield
    $\mathbb{K}_m$ as $P_m(X)$.
  - `subfieldDiscr_simplestQuarticSubfield`, `subfieldIndex_simplestQuarticSubfield`:
    `subfieldDiscr` and `subfieldIndex` of $\mathbb{K}_m$.
  - `simplestQuarticSubfield_injOn`, `eq_of_algEquiv_of_isSimplestQuarticSubfield`,
    `nonempty_algEquiv_iff_eq_of_isSimplestQuarticSubfield`: distinct admissible parameters
    $m \in \mathbb{Z}^+$ (`IsParam m`) yield distinct and pairwise non-isomorphic complex
    subfields $\mathbb{K}_m \subseteq \mathbb{C}$.
- **Exact finite counting reductions and total counting decomposition**:
  - `countingSet_eq_empty_of_ne`, `finite_countingSet`: $N(x, i) = 0$ for $i \notin \{1, 2\}$
    and finiteness of `countingSet x i` for all $x \in \mathbb{R}$.
  - `countingFunction_two_eq_progSqfCount`, `countingFunction_one_eq_sum_progSqfCount`: exact
    reductions of $N(x, 2)$ and $N(x, 1)$ to dyadic progression squarefree counts for $x \ge 16^3$.
  - `totalCountingSet_eq_union`, `disjoint_countingSet_one_two`, `totalCountingFunction_eq_add`:
    $N(x) = N(x, 1) + N(x, 2)$ proved directly from `totalCountingSet`.
- **Theorem 2.2, Corollary, constant discrepancies, and concrete witnesses**:
  - `theorem2_part1`: for $i \neq 1, 2$, $N(x, i) = 0$.
  - `theorem2_part2_two`, `isEquivalent_countingFunction_two`:
    $N(x, 2) \sim \mathrm{trueC2} x^{1/6}$ as $x \to \infty$.
  - `theorem2_part2_one`, `isEquivalent_countingFunction_one`:
    $N(x, 1) \sim \mathrm{trueC1} x^{1/6}$ as $x \to \infty$.
  - `corollary_totalCounting`, `isEquivalent_totalCounting`:
    $N(x) \sim \mathrm{trueTotalConst} x^{1/6}$ as $x \to \infty$.
  - `not_tendsto_countingFunction_two_paperC2`, `not_isEquivalent_countingFunction_two_paperC2`,
    `not_tendsto_countingFunction_one_paperC1`, `not_isEquivalent_countingFunction_one_paperC1`,
    `not_tendsto_totalCounting_paperTotalConst`, `not_isEquivalent_totalCounting_paperTotalConst`:
    formal refutations of the literal constants stated in Theorem 2.2 (2) and Corollary.
  - `simplestQuartic_witness_m1`, `simplestQuartic_witness_m2`, `simplestQuartic_witness_m4`,
    `simplestQuartic_witness_m8`, `simplestQuartic_witness_m16`: joint intended-domain witnesses
    for all parity and $v_2(m)$ cases on canonical subfields $\mathbb{K}_m \subseteq \mathbb{C}$.

## Source correspondence

- Section 1.3 ($P_m$ and $P_{-m}$ generate the same extension):
  `adjoin_neg_ratPoly_eq_simplestQuarticSubfield`.
- Equation (2.1) and Theorem 2.2, Part 1: `theorem2_part1`.
- Theorem 2.2, Part 2: `theorem2_part2_one`, `isEquivalent_countingFunction_one`,
  `theorem2_part2_two`, `isEquivalent_countingFunction_two`,
  `not_tendsto_countingFunction_one_paperC1`, `not_isEquivalent_countingFunction_one_paperC1`,
  `not_tendsto_countingFunction_two_paperC2`, `not_isEquivalent_countingFunction_two_paperC2`.
- Corollary (`N(x) = N(x, 1) + N(x, 2)` and asymptotic): `totalCountingFunction_eq_add`,
  `corollary_totalCounting`, `isEquivalent_totalCounting`,
  `not_tendsto_totalCounting_paperTotalConst`, `not_isEquivalent_totalCounting_paperTotalConst`.

## Formalization notes

In `arXiv:1801.02232v2`, Theorem 2.2 (2) and its Corollary undercount two of the four
dyadic parameter branches by a factor of $2$:
- In $C_2$, counting positive odd $m \le M$ with $D(\mathbb{K}_m) = (m^2 + 16)^3 \le x$ gives
  $m \sim x^{1/6}$ in one residue class modulo $2$, giving leading coefficient $1/2$ rather than
  $1/4$ (formally refuted in `not_tendsto_countingFunction_two_paperC2` and
  `not_isEquivalent_countingFunction_two_paperC2`).
- In $C_1$, counting positive $m \equiv 2 \pmod 4$ with $D(\mathbb{K}_m) = (m^2 + 16)^3 / 4 \le x$
  gives $m \sim (4x)^{1/6}$ of density $1/4$ in one residue class modulo $4$, giving coefficient
  $(4x)^{1/6}/4 = 1 / (2 \cdot 4^{1/3})$ rather than $1 / (4 \cdot 4^{1/3})$ (formally refuted in
  `not_tendsto_countingFunction_one_paperC1` and `not_isEquivalent_countingFunction_one_paperC1`);
  the $m \equiv 4 \pmod 8$ and $m \equiv 0 \pmod 8$ branches have coefficients $1/(4\sqrt[3]{2})$
  and $1/4$ respectively.
- Consequently the corollary constant for $N(x)$ is $1/(2\sqrt[3]{4}) + 1/(4\sqrt[3]{2}) + 3/4$
  multiplied by the Euler product, rather than $1/(4\sqrt[3]{4}) + 1/(4\sqrt[3]{2}) + 1/2$
  (formally refuted in `not_tendsto_totalCounting_paperTotalConst` and
  `not_isEquivalent_totalCounting_paperTotalConst`).
-/

@[expose] public section

open Filter NumberField Polynomial Asymptotics
open scoped NumberField Topology

namespace Papers.arxiv_1801_02232

/-! ### Signed Polynomial Symmetry, Subfield Invariants, and Injectivity -/

section SubfieldInvariants

/-- For any `m : ℕ`, if `ζ : ℂ` is a root of the negated-parameter polynomial
`X^4 + m X^3 - 6 X^2 - m X + 1`, then `-ζ` is a root of `ratPoly m` and
`ℚ(ζ) = simplestQuarticSubfield m`. -/
theorem adjoin_neg_ratPoly_eq_simplestQuarticSubfield (m : ℕ) {ζ : ℂ}
    (hζ : aeval ζ (X ^ 4 + C (m : ℚ) * X ^ 3 - 6 * X ^ 2 - C (m : ℚ) * X + 1) = 0) :
    IntermediateField.adjoin ℚ {ζ} = simplestQuarticSubfield m := by
  have hneg : aeval (-ζ) (ratPoly m) = 0 := by
    rw [aeval_ratPoly]
    have hζ' : ζ ^ 4 + (m : ℂ) * ζ ^ 3 - 6 * ζ ^ 2 - (m : ℂ) * ζ + 1 = 0 := by
      simpa [map_ofNat] using hζ
    linear_combination hζ'
  have hadj_neg : IntermediateField.adjoin ℚ {ζ} = IntermediateField.adjoin ℚ {-ζ} := by
    refine le_antisymm ?_ ?_
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hm : -ζ ∈ IntermediateField.adjoin ℚ {-ζ} :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      simpa using neg_mem hm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have hm : ζ ∈ IntermediateField.adjoin ℚ {ζ} :=
        IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
      exact neg_mem hm
  exact hadj_neg.trans (adjoin_eq_simplestQuarticSubfield hneg)

/-- Discriminant of the canonical subfield `simplestQuarticSubfield m` for `IsParam m`. -/
theorem subfieldDiscr_simplestQuarticSubfield {m : ℕ} (hm : IsParam m) :
    subfieldDiscr (isSimplestQuarticSubfield_simplestQuarticSubfield hm) = expectedDiscr m := by
  rw [subfieldDiscr_eq]
  exact discr_eq_expectedDiscr hm (aeval_simplestQuarticGen m) (adjoin_simplestQuarticGen_eq_top m)

/-- Field index of the canonical subfield `simplestQuarticSubfield m` for `IsParam m`. -/
theorem subfieldIndex_simplestQuarticSubfield {m : ℕ} (hm : IsParam m) :
    subfieldIndex (isSimplestQuarticSubfield_simplestQuarticSubfield hm) =
      if m % 2 = 1 then 2 else 1 := by
  rw [subfieldIndex_eq]
  exact theorem1_part1 hm (aeval_simplestQuarticGen m) (adjoin_simplestQuarticGen_eq_top m)

private lemma natAbs_expectedDiscr_factorization_two {m : ℕ} (hm : 0 < m) :
    (expectedDiscr m).natAbs.factorization 2 =
      if m % 2 = 1 then 0
      else if m % 4 = 2 then 4
      else if m % 8 = 4 then 11
      else 6 := by
  have hmod : m % 2 = 1 ∨ m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
  rcases hmod with h1 | h2 | h4 | h8
  · obtain ⟨k, hmk⟩ : ∃ k : ℕ, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have hodd_sq : ¬ 2 ∣ m ^ 2 + 16 := by
      have : m ^ 2 + 16 = 2 * (2 * k ^ 2 + 2 * k + 8) + 1 := by rw [hmk]; ring
      omega
    have hv : (m ^ 2 + 16).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hodd_sq
    have he : (expectedDiscr m).natAbs = (m ^ 2 + 16) ^ 3 := by
      rw [expectedDiscr_of_mod_two_eq_one h1]
      exact_mod_cast Int.natAbs_natCast ((m ^ 2 + 16) ^ 3)
    rw [he, Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hv]
    simp [h1]
  · obtain ⟨k, hmk⟩ : ∃ k : ℕ, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    have hfac_eq : m ^ 2 + 16 = 4 * (4 * k ^ 2 + 4 * k + 5) := by rw [hmk]; ring
    have hodd_cof : ¬ 2 ∣ 4 * k ^ 2 + 4 * k + 5 := by omega
    have h4 : (4 : ℕ).factorization 2 = 2 := by
      have hp : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [hp, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hv_sq : (m ^ 2 + 16).factorization 2 = 2 := by
      rw [hfac_eq, Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
        h4, Nat.factorization_eq_zero_of_not_dvd hodd_cof]
    have he : 4 * (expectedDiscr m).natAbs = (m ^ 2 + 16) ^ 3 := by
      have hmul := four_mul_expectedDiscr_of_mod_four_eq_two h2
      have hpos_e := expectedDiscr_pos hm
      have habs : ((expectedDiscr m).natAbs : ℤ) = expectedDiscr m :=
        Int.natAbs_of_nonneg hpos_e.le
      have hcast :
          ((4 * (expectedDiscr m).natAbs : ℕ) : ℤ) = (((m ^ 2 + 16) ^ 3 : ℕ) : ℤ) := by
        calc
          ((4 * (expectedDiscr m).natAbs : ℕ) : ℤ)
              = 4 * ((expectedDiscr m).natAbs : ℤ) := by norm_cast
          _ = 4 * expectedDiscr m := by rw [habs]
          _ = ((m : ℤ) ^ 2 + 16) ^ 3 := hmul
          _ = (((m ^ 2 + 16) ^ 3 : ℕ) : ℤ) := by norm_cast
      exact Int.ofNat.inj hcast
    have he_ne : (expectedDiscr m).natAbs ≠ 0 := by have := expectedDiscr_pos hm; omega
    have hv4 := congrArg (fun n ↦ n.factorization 2) he
    rw [Nat.factorization_mul (by decide) he_ne, Finsupp.coe_add, Pi.add_apply, h4,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hv_sq] at hv4
    have h1' : m % 2 ≠ 1 := by omega
    simp only [h1', ↓reduceIte, h2]
    omega
  · obtain ⟨k, hmk⟩ : ∃ k : ℕ, m = 8 * k + 4 := ⟨m / 8, by omega⟩
    have hfac_eq : m ^ 2 + 16 = 32 * (2 * k ^ 2 + 2 * k + 1) := by rw [hmk]; ring
    have hodd_cof : ¬ 2 ∣ 2 * k ^ 2 + 2 * k + 1 := by omega
    have h32 : (32 : ℕ).factorization 2 = 5 := by
      have hp : (32 : ℕ) = 2 ^ 5 := by norm_num
      rw [hp, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h16 : (16 : ℕ).factorization 2 = 4 := by
      have hp : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [hp, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hv_sq : (m ^ 2 + 16).factorization 2 = 5 := by
      rw [hfac_eq, Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
        h32, Nat.factorization_eq_zero_of_not_dvd hodd_cof]
    have he : 16 * (expectedDiscr m).natAbs = (m ^ 2 + 16) ^ 3 := by
      have hmul := sixteen_mul_expectedDiscr_of_mod_eight_eq_four h4
      have hpos_e := expectedDiscr_pos hm
      have habs : ((expectedDiscr m).natAbs : ℤ) = expectedDiscr m :=
        Int.natAbs_of_nonneg hpos_e.le
      have hcast :
          ((16 * (expectedDiscr m).natAbs : ℕ) : ℤ) = (((m ^ 2 + 16) ^ 3 : ℕ) : ℤ) := by
        calc
          ((16 * (expectedDiscr m).natAbs : ℕ) : ℤ)
              = 16 * ((expectedDiscr m).natAbs : ℤ) := by norm_cast
          _ = 16 * expectedDiscr m := by rw [habs]
          _ = ((m : ℤ) ^ 2 + 16) ^ 3 := hmul
          _ = (((m ^ 2 + 16) ^ 3 : ℕ) : ℤ) := by norm_cast
      exact Int.ofNat.inj hcast
    have he_ne : (expectedDiscr m).natAbs ≠ 0 := by have := expectedDiscr_pos hm; omega
    have hv16 := congrArg (fun n ↦ n.factorization 2) he
    rw [Nat.factorization_mul (by decide) he_ne, Finsupp.coe_add, Pi.add_apply, h16,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hv_sq] at hv16
    have h1' : m % 2 ≠ 1 := by omega
    have h2' : m % 4 ≠ 2 := by omega
    simp only [h1', ↓reduceIte, h2', h4]
    omega
  · obtain ⟨k, hmk⟩ : ∃ k : ℕ, m = 8 * k := ⟨m / 8, by omega⟩
    have hfac_eq : m ^ 2 + 16 = 16 * (4 * k ^ 2 + 1) := by rw [hmk]; ring
    have hodd_cof : ¬ 2 ∣ 4 * k ^ 2 + 1 := by omega
    have h16 : (16 : ℕ).factorization 2 = 4 := by
      have hp : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [hp, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have h64 : (64 : ℕ).factorization 2 = 6 := by
      have hp : (64 : ℕ) = 2 ^ 6 := by norm_num
      rw [hp, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hv_sq : (m ^ 2 + 16).factorization 2 = 4 := by
      rw [hfac_eq, Nat.factorization_mul (by decide) (by omega), Finsupp.coe_add, Pi.add_apply,
        h16, Nat.factorization_eq_zero_of_not_dvd hodd_cof]
    have he : 64 * (expectedDiscr m).natAbs = (m ^ 2 + 16) ^ 3 := by
      have hmul := sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero h8
      have hpos_e := expectedDiscr_pos hm
      have habs : ((expectedDiscr m).natAbs : ℤ) = expectedDiscr m :=
        Int.natAbs_of_nonneg hpos_e.le
      have hcast :
          ((64 * (expectedDiscr m).natAbs : ℕ) : ℤ) = (((m ^ 2 + 16) ^ 3 : ℕ) : ℤ) := by
        calc
          ((64 * (expectedDiscr m).natAbs : ℕ) : ℤ)
              = 64 * ((expectedDiscr m).natAbs : ℤ) := by norm_cast
          _ = 64 * expectedDiscr m := by rw [habs]
          _ = ((m : ℤ) ^ 2 + 16) ^ 3 := hmul
          _ = (((m ^ 2 + 16) ^ 3 : ℕ) : ℤ) := by norm_cast
      exact Int.ofNat.inj hcast
    have he_ne : (expectedDiscr m).natAbs ≠ 0 := by have := expectedDiscr_pos hm; omega
    have hv64 := congrArg (fun n ↦ n.factorization 2) he
    rw [Nat.factorization_mul (by decide) he_ne, Finsupp.coe_add, Pi.add_apply, h64,
      Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hv_sq] at hv64
    have h1' : m % 2 ≠ 1 := by omega
    have h2' : m % 4 ≠ 2 := by omega
    have h4' : m % 8 ≠ 4 := by omega
    simp only [h1', ↓reduceIte, h2', h4']
    omega

private lemma expectedDiscr_injOn : Set.InjOn expectedDiscr {m : ℕ | 0 < m} := by
  intro m₁ hm₁ m₂ hm₂ hdisc
  have hfac := congrArg (fun d : ℤ ↦ d.natAbs.factorization 2) hdisc
  rw [natAbs_expectedDiscr_factorization_two hm₁,
    natAbs_expectedDiscr_factorization_two hm₂] at hfac
  have hmod₁ : m₁ % 2 = 1 ∨ m₁ % 4 = 2 ∨ m₁ % 8 = 4 ∨ m₁ % 8 = 0 := by omega
  have hmod₂ : m₂ % 2 = 1 ∨ m₂ % 4 = 2 ∨ m₂ % 8 = 4 ∨ m₂ % 8 = 0 := by omega
  have hcube : ((m₁ : ℤ) ^ 2 + 16) ^ 3 = ((m₂ : ℤ) ^ 2 + 16) ^ 3 := by
    rcases hmod₁ with h1a | h1b | h1c | h1d <;> rcases hmod₂ with h2a | h2b | h2c | h2d
    · rw [← expectedDiscr_of_mod_two_eq_one h1a, ← expectedDiscr_of_mod_two_eq_one h2a, hdisc]
    · simp only [h1a, ↓reduceIte, show m₂ % 2 ≠ 1 by omega, h2b] at hfac; omega
    · simp only [h1a, ↓reduceIte, show m₂ % 2 ≠ 1 by omega,
        show m₂ % 4 ≠ 2 by omega, h2c] at hfac; omega
    · simp only [h1a, ↓reduceIte, show m₂ % 2 ≠ 1 by omega,
        show m₂ % 4 ≠ 2 by omega, show m₂ % 8 ≠ 4 by omega] at hfac; omega
    · simp only [show m₁ % 2 ≠ 1 by omega, h1b, ↓reduceIte, h2a] at hfac; omega
    · rw [← four_mul_expectedDiscr_of_mod_four_eq_two h1b,
        ← four_mul_expectedDiscr_of_mod_four_eq_two h2b, hdisc]
    · simp only [show m₁ % 2 ≠ 1 by omega, h1b, ↓reduceIte,
        show m₂ % 2 ≠ 1 by omega, show m₂ % 4 ≠ 2 by omega, h2c] at hfac; omega
    · simp only [show m₁ % 2 ≠ 1 by omega, h1b, ↓reduceIte,
        show m₂ % 2 ≠ 1 by omega, show m₂ % 4 ≠ 2 by omega, show m₂ % 8 ≠ 4 by omega] at hfac
      omega
    · simp only [show m₁ % 2 ≠ 1 by omega, show m₁ % 4 ≠ 2 by omega, h1c, ↓reduceIte,
        h2a] at hfac; omega
    · simp only [show m₁ % 2 ≠ 1 by omega, show m₁ % 4 ≠ 2 by omega, h1c, ↓reduceIte,
        show m₂ % 2 ≠ 1 by omega, h2b] at hfac; omega
    · rw [← sixteen_mul_expectedDiscr_of_mod_eight_eq_four h1c,
        ← sixteen_mul_expectedDiscr_of_mod_eight_eq_four h2c, hdisc]
    · simp only [show m₁ % 2 ≠ 1 by omega, show m₁ % 4 ≠ 2 by omega, h1c, ↓reduceIte,
        show m₂ % 2 ≠ 1 by omega, show m₂ % 4 ≠ 2 by omega, show m₂ % 8 ≠ 4 by omega] at hfac
      omega
    · simp only [show m₁ % 2 ≠ 1 by omega, show m₁ % 4 ≠ 2 by omega,
        show m₁ % 8 ≠ 4 by omega, ↓reduceIte, h2a] at hfac; omega
    · simp only [show m₁ % 2 ≠ 1 by omega, show m₁ % 4 ≠ 2 by omega,
        show m₁ % 8 ≠ 4 by omega, ↓reduceIte, show m₂ % 2 ≠ 1 by omega, h2b] at hfac; omega
    · simp only [show m₁ % 2 ≠ 1 by omega, show m₁ % 4 ≠ 2 by omega,
        show m₁ % 8 ≠ 4 by omega, ↓reduceIte, show m₂ % 2 ≠ 1 by omega,
        show m₂ % 4 ≠ 2 by omega, h2c] at hfac; omega
    · rw [← sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero h1d,
        ← sixtyfour_mul_expectedDiscr_of_mod_eight_eq_zero h2d, hdisc]
  have hdiff : (((m₁ : ℤ) ^ 2 + 16) - ((m₂ : ℤ) ^ 2 + 16)) *
      (((m₁ : ℤ) ^ 2 + 16) ^ 2 + ((m₁ : ℤ) ^ 2 + 16) * ((m₂ : ℤ) ^ 2 + 16) +
        ((m₂ : ℤ) ^ 2 + 16) ^ 2) = 0 := by
    linear_combination hcube
  have hpos2 : 0 < ((m₁ : ℤ) ^ 2 + 16) ^ 2 + ((m₁ : ℤ) ^ 2 + 16) * ((m₂ : ℤ) ^ 2 + 16) +
      ((m₂ : ℤ) ^ 2 + 16) ^ 2 := by positivity
  have hsq : (m₁ : ℤ) ^ 2 + 16 = (m₂ : ℤ) ^ 2 + 16 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hpos2.ne')
  have hm_sq : (m₁ : ℤ) ^ 2 = (m₂ : ℤ) ^ 2 := by linarith
  have hm_eq : (m₁ : ℤ) = m₂ := by nlinarith
  exact Int.ofNat.inj hm_eq

/-- Distinct admissible parameters `m : ℕ` (`IsParam m`) determine distinct canonical complex
subfields `simplestQuarticSubfield m ⊆ ℂ`. -/
theorem simplestQuarticSubfield_injOn : Set.InjOn simplestQuarticSubfield {m : ℕ | IsParam m} := by
  intro m₁ hm₁ m₂ hm₂ heq
  have hdisc₁ := subfieldDiscr_simplestQuarticSubfield hm₁
  have hdisc₂ := subfieldDiscr_simplestQuarticSubfield hm₂
  have hdisc_eq : expectedDiscr m₁ = expectedDiscr m₂ := by
    rw [← hdisc₁, ← hdisc₂, subfieldDiscr_eq, subfieldDiscr_eq]
    exact NumberField.discr_eq_discr_of_algEquiv (simplestQuarticSubfield m₁)
      (IntermediateField.equivOfEq heq)
  exact expectedDiscr_injOn hm₁.pos hm₂.pos hdisc_eq

/-- Any two `ℚ`-isomorphic simplest quartic subfields `E₁, E₂ ⊆ ℂ` are equal as subfields of
`ℂ`. -/
theorem eq_of_algEquiv_of_isSimplestQuarticSubfield {E₁ E₂ : IntermediateField ℚ ℂ}
    (hE₁ : IsSimplestQuarticSubfield E₁) (hE₂ : IsSimplestQuarticSubfield E₂)
    (e : E₁ ≃ₐ[ℚ] E₂) : E₁ = E₂ := by
  obtain ⟨m₁, hm₁, rfl⟩ := exists_eq_simplestQuarticSubfield hE₁
  obtain ⟨m₂, hm₂, rfl⟩ := exists_eq_simplestQuarticSubfield hE₂
  refine congrArg simplestQuarticSubfield (expectedDiscr_injOn hm₁.pos hm₂.pos ?_)
  rw [← subfieldDiscr_simplestQuarticSubfield hm₁, ← subfieldDiscr_simplestQuarticSubfield hm₂,
    subfieldDiscr_eq, subfieldDiscr_eq]
  exact NumberField.discr_eq_discr_of_algEquiv (simplestQuarticSubfield m₁) e

/-- Two simplest quartic subfields `E₁, E₂ ⊆ ℂ` are `ℚ`-algebra isomorphic if and only if they
are equal as subfields of `ℂ`. -/
theorem nonempty_algEquiv_iff_eq_of_isSimplestQuarticSubfield {E₁ E₂ : IntermediateField ℚ ℂ}
    (hE₁ : IsSimplestQuarticSubfield E₁) (hE₂ : IsSimplestQuarticSubfield E₂) :
    Nonempty (E₁ ≃ₐ[ℚ] E₂) ↔ E₁ = E₂ :=
  ⟨fun ⟨e⟩ ↦ eq_of_algEquiv_of_isSimplestQuarticSubfield hE₁ hE₂ e,
   fun h ↦ ⟨IntermediateField.equivOfEq h⟩⟩

end SubfieldInvariants

/-! ### Exact Reduction of Field Counting Functions to Progression Counts -/

section CountingReductions

/-- For `i ≠ 1` and `i ≠ 2`, the counting set `countingSet x i` is empty. -/
theorem countingSet_eq_empty_of_ne (x : ℝ) {i : ℕ} (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    countingSet x i = ∅ := by
  ext E
  simp only [mem_countingSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro hE _ hind
  obtain ⟨m, hm, rfl⟩ := exists_eq_simplestQuarticSubfield hE
  have hind' := subfieldIndex_simplestQuarticSubfield hm
  rw [hind'] at hind
  split_ifs at hind <;> omega

private lemma param_le_discCutoff_iff {m : ℕ} {C : ℕ} (hC : 0 < C)
    (hdvd : (C : ℤ) ∣ ((m : ℤ) ^ 2 + 16) ^ 3) {x : ℝ} (hx : 16 ^ 3 ≤ (C : ℝ) * x) :
    ((((m : ℤ) ^ 2 + 16) ^ 3 / (C : ℤ) : ℤ) : ℝ) ≤ x ↔
      m ≤ Nat.floor (Real.sqrt (((C : ℝ) * x) ^ (1 / 3 : ℝ) - 16)) := by
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC
  have hcx0 : 0 ≤ (C : ℝ) * x := by linarith
  have h16 : (16 : ℝ) ≤ ((C : ℝ) * x) ^ (1 / 3 : ℝ) := by
    have : (16 : ℝ) = ((16 : ℝ) ^ (3 : ℕ)) ^ ((3 : ℕ)⁻¹ : ℝ) :=
      (Real.pow_rpow_inv_natCast (by norm_num) (by decide)).symm
    rw [this, show ((3 : ℕ)⁻¹ : ℝ) = (1 / 3 : ℝ) by norm_num]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  obtain ⟨q, hq⟩ := hdvd
  have hdiv : ((m : ℤ) ^ 2 + 16) ^ 3 / (C : ℤ) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hC.ne')]
  have h1 : ((((m : ℤ) ^ 2 + 16) ^ 3 / (C : ℤ) : ℤ) : ℝ) ≤ x ↔
      ((m : ℝ) ^ 2 + 16) ^ 3 ≤ (C : ℝ) * x := by
    rw [hdiv]
    have hq_real : (C : ℝ) * (q : ℝ) = ((m : ℝ) ^ 2 + 16) ^ 3 := by exact_mod_cast hq.symm
    calc (q : ℝ) ≤ x ↔ (C : ℝ) * (q : ℝ) ≤ (C : ℝ) * x := (mul_le_mul_iff_right₀ hCpos).symm
      _ ↔ ((m : ℝ) ^ 2 + 16) ^ 3 ≤ (C : ℝ) * x := by rw [hq_real]
  have h2 : ((m : ℝ) ^ 2 + 16) ^ 3 ≤ (C : ℝ) * x ↔
      (m : ℝ) ^ 2 + 16 ≤ ((C : ℝ) * x) ^ (1 / 3 : ℝ) := by
    have hcx_pow : (((C : ℝ) * x) ^ (1 / 3 : ℝ)) ^ 3 = (C : ℝ) * x := by
      rw [show (1 / 3 : ℝ) = ((3 : ℕ)⁻¹ : ℝ) by norm_num]
      exact Real.rpow_inv_natCast_pow hcx0 (by decide)
    constructor
    · intro hle
      have hr := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have hl : (((m : ℝ) ^ 2 + 16) ^ 3) ^ (1 / 3 : ℝ) = (m : ℝ) ^ 2 + 16 := by
        rw [show (1 / 3 : ℝ) = ((3 : ℕ)⁻¹ : ℝ) by norm_num]
        exact Real.pow_rpow_inv_natCast (by positivity) (by decide)
      rwa [hl] at hr
    · intro hle
      calc ((m : ℝ) ^ 2 + 16) ^ 3 ≤ (((C : ℝ) * x) ^ (1 / 3 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hle 3
        _ = (C : ℝ) * x := hcx_pow
  have h3 : (m : ℝ) ^ 2 + 16 ≤ ((C : ℝ) * x) ^ (1 / 3 : ℝ) ↔
      m ≤ Nat.floor (Real.sqrt (((C : ℝ) * x) ^ (1 / 3 : ℝ) - 16)) := by
    have hsub : 0 ≤ ((C : ℝ) * x) ^ (1 / 3 : ℝ) - 16 := by linarith
    have hsqrt : 0 ≤ Real.sqrt (((C : ℝ) * x) ^ (1 / 3 : ℝ) - 16) := Real.sqrt_nonneg _
    rw [Nat.le_floor_iff hsqrt]
    constructor
    · intro h
      exact Real.le_sqrt_of_sq_le (by linarith)
    · intro hm_sqrt
      have hsq : (m : ℝ) ^ 2 ≤ ((C : ℝ) * x) ^ (1 / 3 : ℝ) - 16 :=
        (Real.le_sqrt (by positivity) hsub).mp hm_sqrt
      linarith
  exact h1.trans (h2.trans h3)

private lemma countingSet_two_eq_image {x : ℝ} (hx : 16 ^ 3 ≤ x) :
    countingSet x 2 =
      simplestQuarticSubfield ''
        (progSqfSet (Nat.floor (Real.sqrt (x ^ (1 / 3 : ℝ) - 16))) 2 1 : Set ℕ) := by
  let M := Nat.floor (Real.sqrt (x ^ (1 / 3 : ℝ) - 16))
  ext E
  simp only [mem_countingSet_iff, Set.mem_image, Finset.mem_coe, mem_progSqfSet_iff]
  constructor
  · rintro ⟨hE, hdisc, hind⟩
    obtain ⟨m, hm, rfl⟩ := exists_eq_simplestQuarticSubfield hE
    have hdisc' := subfieldDiscr_simplestQuarticSubfield hm
    have hind' := subfieldIndex_simplestQuarticSubfield hm
    rw [hind'] at hind
    have hm2 : m % 2 = 1 := by
      by_contra hne
      simp [hne] at hind
    rw [hdisc', expectedDiscr_of_mod_two_eq_one hm2] at hdisc
    have hle : m ≤ M := by
      have hiff := param_le_discCutoff_iff (m := m) (C := 1) (by decide) (one_dvd _)
        (by simpa using hx)
      simp only [Nat.cast_one, Int.ediv_one, one_mul] at hiff
      exact hiff.mp (by simpa using hdisc)
    exact ⟨m, ⟨hm.pos, hle, hm2, hm.squarefree_ordCompl⟩, rfl⟩
  · rintro ⟨m, ⟨hm0, hmM, hm2, hsqf⟩, rfl⟩
    have hm : IsParam m := ⟨hm0, hsqf⟩
    refine ⟨isSimplestQuarticSubfield_simplestQuarticSubfield hm, ?_, ?_⟩
    · rw [subfieldDiscr_simplestQuarticSubfield hm, expectedDiscr_of_mod_two_eq_one hm2]
      have hiff := param_le_discCutoff_iff (m := m) (C := 1) (by decide) (one_dvd _)
        (by simpa using hx)
      simp only [Nat.cast_one, Int.ediv_one, one_mul] at hiff
      simpa using hiff.mpr hmM
    · rw [subfieldIndex_simplestQuarticSubfield hm]
      simp [hm2]

/-- Exact reduction of `countingFunction x 2` to `progSqfCount` in `m ≡ 1 (mod 2)` for
`16 ^ 3 ≤ x`. -/
theorem countingFunction_two_eq_progSqfCount {x : ℝ} (hx : 16 ^ 3 ≤ x) :
    countingFunction x 2 = progSqfCount (Nat.floor (Real.sqrt (x ^ (1 / 3 : ℝ) - 16))) 2 1 := by
  let M := Nat.floor (Real.sqrt (x ^ (1 / 3 : ℝ) - 16))
  have hinj : Set.InjOn simplestQuarticSubfield (progSqfSet M 2 1 : Set ℕ) :=
    simplestQuarticSubfield_injOn.mono fun m hm ↦ by
      have hm' := mem_progSqfSet_iff.mp (Finset.mem_coe.mp hm)
      exact ⟨hm'.1, hm'.2.2.2⟩
  rw [countingFunction_def, countingSet_two_eq_image hx, hinj.ncard_image, Set.ncard_coe_finset,
    progSqfCount_def]

private lemma countingSet_one_eq_image {x : ℝ} (hx : 16 ^ 3 ≤ x) :
    let M₁ := Nat.floor (Real.sqrt (((4 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))
    let M₂ := Nat.floor (Real.sqrt (((16 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))
    let M₃ := Nat.floor (Real.sqrt (((64 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))
    countingSet x 1 =
      simplestQuarticSubfield ''
        ((progSqfSet M₁ 4 2 ∪ progSqfSet M₂ 8 4 ∪ progSqfSet M₃ 8 0 : Finset ℕ) : Set ℕ) := by
  intro M₁ M₂ M₃
  have hx4 : (16 : ℝ) ^ 3 ≤ (4 : ℕ) * x := by norm_num; linarith
  have hx16 : (16 : ℝ) ^ 3 ≤ (16 : ℕ) * x := by norm_num; linarith
  have hx64 : (16 : ℝ) ^ 3 ≤ (64 : ℕ) * x := by norm_num; linarith
  ext E
  simp only [mem_countingSet_iff, Set.mem_image, Finset.mem_coe, Finset.mem_union]
  constructor
  · rintro ⟨hE, hdisc, hind⟩
    obtain ⟨m, hm, rfl⟩ := exists_eq_simplestQuarticSubfield hE
    have hdisc' := subfieldDiscr_simplestQuarticSubfield hm
    have hind' := subfieldIndex_simplestQuarticSubfield hm
    rw [hind'] at hind
    have hme : m % 2 = 0 := by
      by_contra hne
      have h1 : m % 2 = 1 := by omega
      simp [h1] at hind
    have hcases : m % 4 = 2 ∨ m % 8 = 4 ∨ m % 8 = 0 := by omega
    refine ⟨m, ?_, rfl⟩
    rcases hcases with h4 | h8 | h8
    · left; left
      have hiff := param_le_discCutoff_iff (m := m) (C := 4) (by decide)
        (four_dvd_sq_add_sixteen_cube hme) hx4
      rw [hdisc', expectedDiscr_of_mod_four_eq_two h4] at hdisc
      exact mem_progSqfSet_iff.mpr ⟨hm.pos, hiff.mp hdisc, h4, hm.squarefree_ordCompl⟩
    · left; right
      have hiff := param_le_discCutoff_iff (m := m) (C := 16) (by decide)
        (sixteen_dvd_sq_add_sixteen_cube (by omega)) hx16
      rw [hdisc', expectedDiscr_of_mod_eight_eq_four h8] at hdisc
      exact mem_progSqfSet_iff.mpr ⟨hm.pos, hiff.mp hdisc, h8, hm.squarefree_ordCompl⟩
    · right
      have hiff := param_le_discCutoff_iff (m := m) (C := 64) (by decide)
        (sixtyfour_dvd_sq_add_sixteen_cube h8) hx64
      rw [hdisc', expectedDiscr_of_mod_eight_eq_zero h8] at hdisc
      exact mem_progSqfSet_iff.mpr ⟨hm.pos, hiff.mp hdisc, h8, hm.squarefree_ordCompl⟩
  · rintro ⟨m, (hm1 | hm2) | hm3, rfl⟩
    · obtain ⟨hm0, hmM, h4, hsqf⟩ := mem_progSqfSet_iff.mp hm1
      have hm : IsParam m := ⟨hm0, hsqf⟩
      have hme : m % 2 = 0 := by omega
      refine ⟨isSimplestQuarticSubfield_simplestQuarticSubfield hm, ?_, ?_⟩
      · rw [subfieldDiscr_simplestQuarticSubfield hm, expectedDiscr_of_mod_four_eq_two h4]
        exact (param_le_discCutoff_iff (m := m) (C := 4) (by decide)
          (four_dvd_sq_add_sixteen_cube hme) hx4).mpr hmM
      · rw [subfieldIndex_simplestQuarticSubfield hm]
        simp [show m % 2 ≠ 1 by omega]
    · obtain ⟨hm0, hmM, h8, hsqf⟩ := mem_progSqfSet_iff.mp hm2
      have hm : IsParam m := ⟨hm0, hsqf⟩
      refine ⟨isSimplestQuarticSubfield_simplestQuarticSubfield hm, ?_, ?_⟩
      · rw [subfieldDiscr_simplestQuarticSubfield hm, expectedDiscr_of_mod_eight_eq_four h8]
        exact (param_le_discCutoff_iff (m := m) (C := 16) (by decide)
          (sixteen_dvd_sq_add_sixteen_cube (by omega)) hx16).mpr hmM
      · rw [subfieldIndex_simplestQuarticSubfield hm]
        simp [show m % 2 ≠ 1 by omega]
    · obtain ⟨hm0, hmM, h8, hsqf⟩ := mem_progSqfSet_iff.mp hm3
      have hm : IsParam m := ⟨hm0, hsqf⟩
      refine ⟨isSimplestQuarticSubfield_simplestQuarticSubfield hm, ?_, ?_⟩
      · rw [subfieldDiscr_simplestQuarticSubfield hm, expectedDiscr_of_mod_eight_eq_zero h8]
        exact (param_le_discCutoff_iff (m := m) (C := 64) (by decide)
          (sixtyfour_dvd_sq_add_sixteen_cube h8) hx64).mpr hmM
      · rw [subfieldIndex_simplestQuarticSubfield hm]
        simp [show m % 2 ≠ 1 by omega]

/-- Exact reduction of `countingFunction x 1` to the sum of the three even dyadic progression
counts `m ≡ 2 (mod 4)`, `m ≡ 4 (mod 8)`, and `m ≡ 0 (mod 8)` for `16 ^ 3 ≤ x`. -/
theorem countingFunction_one_eq_sum_progSqfCount {x : ℝ} (hx : 16 ^ 3 ≤ x) :
    countingFunction x 1 =
      progSqfCount (Nat.floor (Real.sqrt (((4 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))) 4 2 +
      progSqfCount (Nat.floor (Real.sqrt (((16 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))) 8 4 +
      progSqfCount (Nat.floor (Real.sqrt (((64 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))) 8 0 := by
  let M₁ := Nat.floor (Real.sqrt (((4 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))
  let M₂ := Nat.floor (Real.sqrt (((16 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))
  let M₃ := Nat.floor (Real.sqrt (((64 : ℝ) * x) ^ (1 / 3 : ℝ) - 16))
  let S₁ : Finset ℕ := progSqfSet M₁ 4 2
  let S₂ : Finset ℕ := progSqfSet M₂ 8 4
  let S₃ : Finset ℕ := progSqfSet M₃ 8 0
  have hd₁₂ : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun m h₁ h₂ ↦ by
    have hm₁ := (mem_progSqfSet_iff.mp h₁).2.2.1
    have hm₂ := (mem_progSqfSet_iff.mp h₂).2.2.1
    omega
  have hd₁₃ : Disjoint S₁ S₃ := Finset.disjoint_left.mpr fun m h₁ h₃ ↦ by
    have hm₁ := (mem_progSqfSet_iff.mp h₁).2.2.1
    have hm₃ := (mem_progSqfSet_iff.mp h₃).2.2.1
    omega
  have hd₂₃ : Disjoint S₂ S₃ := Finset.disjoint_left.mpr fun m h₂ h₃ ↦ by
    have hm₂ := (mem_progSqfSet_iff.mp h₂).2.2.1
    have hm₃ := (mem_progSqfSet_iff.mp h₃).2.2.1
    omega
  let S : Finset ℕ := S₁ ∪ S₂ ∪ S₃
  have hS_card : S.card = S₁.card + S₂.card + S₃.card := by
    have hd₁₂_₃ : Disjoint (S₁ ∪ S₂) S₃ := Finset.disjoint_union_left.mpr ⟨hd₁₃, hd₂₃⟩
    rw [Finset.card_union_of_disjoint hd₁₂_₃, Finset.card_union_of_disjoint hd₁₂]
  have hinj : Set.InjOn simplestQuarticSubfield (S : Set ℕ) :=
    simplestQuarticSubfield_injOn.mono fun m hm ↦ by
      have hm' : m ∈ S₁ ∨ m ∈ S₂ ∨ m ∈ S₃ := by
        simpa [S, Finset.mem_union] using Finset.mem_coe.mp hm
      rcases hm' with h | h | h
      · have hx' := mem_progSqfSet_iff.mp h; exact ⟨hx'.1, hx'.2.2.2⟩
      · have hx' := mem_progSqfSet_iff.mp h; exact ⟨hx'.1, hx'.2.2.2⟩
      · have hx' := mem_progSqfSet_iff.mp h; exact ⟨hx'.1, hx'.2.2.2⟩
  rw [countingFunction_def, countingSet_one_eq_image hx, hinj.ncard_image, Set.ncard_coe_finset,
    hS_card]
  rfl

/-- Every counting set `countingSet x i` is finite. -/
theorem finite_countingSet (x : ℝ) (i : ℕ) : (countingSet x i).Finite := by
  let x' : ℝ := max x (16 ^ 3)
  have hx' : (16 : ℝ) ^ 3 ≤ x' := le_max_right x (16 ^ 3)
  have hsub : countingSet x i ⊆ countingSet x' i := fun E hE ↦ by
    obtain ⟨h1, h2, h3⟩ := mem_countingSet_iff.mp hE
    exact mem_countingSet_iff.mpr ⟨h1, h2.trans (le_max_left x (16 ^ 3)), h3⟩
  by_cases hi1 : i = 1
  · subst hi1
    refine ((?_ : (countingSet x' 1).Finite)).subset hsub
    rw [countingSet_one_eq_image hx']
    exact (Finset.finite_toSet _).image _
  · by_cases hi2 : i = 2
    · subst hi2
      refine ((?_ : (countingSet x' 2).Finite)).subset hsub
      rw [countingSet_two_eq_image hx']
      exact (Finset.finite_toSet _).image _
    · rw [countingSet_eq_empty_of_ne x hi1 hi2]
      exact Set.finite_empty

/-- `totalCountingSet x` decomposes as `countingSet x 1 ∪ countingSet x 2`. -/
theorem totalCountingSet_eq_union (x : ℝ) :
    totalCountingSet x = countingSet x 1 ∪ countingSet x 2 := by
  ext E
  simp only [mem_totalCountingSet_iff, Set.mem_union, mem_countingSet_iff]
  constructor
  · rintro ⟨hE, hdisc⟩
    obtain ⟨m, hm, rfl⟩ := exists_eq_simplestQuarticSubfield hE
    have hind : subfieldIndex hE = if m % 2 = 1 then 2 else 1 :=
      subfieldIndex_simplestQuarticSubfield hm
    by_cases hm2 : m % 2 = 1
    · exact Or.inr ⟨hE, hdisc, by simp [hind, hm2]⟩
    · exact Or.inl ⟨hE, hdisc, by simp [hind, hm2]⟩
  · rintro (⟨hE, hdisc, _⟩ | ⟨hE, hdisc, _⟩) <;> exact ⟨hE, hdisc⟩

/-- `countingSet x 1` and `countingSet x 2` are disjoint for every `x : ℝ`. -/
theorem disjoint_countingSet_one_two (x : ℝ) :
    Disjoint (countingSet x 1) (countingSet x 2) := by
  rw [Set.disjoint_left]
  intro E h1 h2
  obtain ⟨hE₁, _, hi₁⟩ := mem_countingSet_iff.mp h1
  obtain ⟨_, _, hi₂⟩ := mem_countingSet_iff.mp h2
  exact absurd (hi₁.symm.trans hi₂) (by decide)

/-- The total number `N(x)` of simplest quartic subfields with discriminant `≤ x` equals
`N(x, 1) + N(x, 2)` for every `x : ℝ`. -/
theorem totalCountingFunction_eq_add (x : ℝ) :
    totalCountingFunction x = countingFunction x 1 + countingFunction x 2 := by
  rw [totalCountingFunction_def, totalCountingSet_eq_union, countingFunction_def,
    countingFunction_def]
  exact Set.ncard_union_eq (disjoint_countingSet_one_two x) (finite_countingSet x 1)
    (finite_countingSet x 2)

end CountingReductions

/-! ### Main Counting Asymptotics, Refutation of Literal Constants, and Joint Witnesses -/

section TheoremTwoAndCorollary

private lemma isEquivalent_rpow_one_sixth_iff {f : ℝ → ℝ} {C : ℝ} (hC : C ≠ 0) :
    f ~[atTop] (fun x : ℝ ↦ C * x ^ (1 / 6 : ℝ)) ↔
      Tendsto (fun x : ℝ ↦ f x / x ^ (1 / 6 : ℝ)) atTop (𝓝 C) := by
  have hne : ∀ᶠ x : ℝ in atTop, C * x ^ (1 / 6 : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero hC (Real.rpow_pos_of_pos hx _).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one hne]
  constructor
  · intro h
    have hmul := h.const_mul C
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [Pi.div_apply]
    have hx6 : x ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    field_simp [hC, hx6]
  · intro h
    have hmul := h.const_mul C⁻¹
    rw [inv_mul_cancel₀ hC] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    dsimp [Pi.div_apply]
    have hx6 : x ^ (1 / 6 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
    field_simp [hC, hx6]

/-- For `i ≠ 1, 2` (in particular for `i ∈ {3, 4, 6, 12}`), `countingFunction x i = 0`. -/
theorem theorem2_part1 (x : ℝ) {i : ℕ} (hi1 : i ≠ 1) (hi2 : i ≠ 2) :
    countingFunction x i = 0 := by
  rw [countingFunction_def, countingSet_eq_empty_of_ne x hi1 hi2, Set.ncard_empty]

/-- For index `2`, `countingFunction x 2 / x^(1/6) → trueC2 = (1 / 2) * eulerConst` as `x → ∞`. -/
theorem theorem2_part2_two :
    Tendsto (fun x : ℝ ↦ (countingFunction x 2 : ℝ) / x ^ (1 / 6 : ℝ)) atTop (𝓝 trueC2) := by
  have hlim := tendsto_progSqfCount_discCutoff_div 1 1 (by decide : 1 < 2 ^ 1)
    (C := 1) (by norm_num)
  have hconst : ((1 : ℝ) ^ (1 / 6 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) *
      ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) = trueC2 := by
    rw [trueC2_def, eulerConst_def]
    simp only [eulerFactor_def, Real.one_rpow, Nat.pow_one, Nat.cast_ofNat]
  rw [hconst] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop ((16 : ℝ) ^ 3)] with x hx
  rw [countingFunction_two_eq_progSqfCount hx]
  norm_num

/-- Asymptotic equivalence `N(x, 2) ~ trueC2 * x^(1/6)` as `x → ∞`. -/
theorem isEquivalent_countingFunction_two :
    (fun x : ℝ ↦ (countingFunction x 2 : ℝ)) ~[atTop]
      (fun x : ℝ ↦ trueC2 * x ^ (1 / 6 : ℝ)) :=
  (isEquivalent_rpow_one_sixth_iff trueC2_pos.ne').mpr theorem2_part2_two

/-- For index `1`, `countingFunction x 1 / x^(1/6) → trueC1` as `x → ∞`. -/
theorem theorem2_part2_one :
    Tendsto (fun x : ℝ ↦ (countingFunction x 1 : ℝ) / x ^ (1 / 6 : ℝ)) atTop (𝓝 trueC1) := by
  have hlim₁ := tendsto_progSqfCount_discCutoff_div 2 2 (by decide : 2 < 2 ^ 2)
    (C := 4) (by norm_num)
  have hlim₂ := tendsto_progSqfCount_discCutoff_div 3 4 (by decide : 4 < 2 ^ 3)
    (C := 16) (by norm_num)
  have hlim₃ := tendsto_progSqfCount_discCutoff_div 3 0 (by decide : 0 < 2 ^ 3)
    (C := 64) (by norm_num)
  have hsum := (hlim₁.add hlim₂).add hlim₃
  have h4 : (4 : ℝ) ^ (1 / 6 : ℝ) = 2 / (4 : ℝ) ^ (1 / 3 : ℝ) := by
    have hp : (4 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hp, ← Real.rpow_add (by norm_num)]
    norm_num
  have h16 : (16 : ℝ) ^ (1 / 6 : ℝ) = 2 / (2 : ℝ) ^ (1 / 3 : ℝ) := by
    have hp : (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hp, show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have h64 : (64 : ℝ) ^ (1 / 6 : ℝ) = 2 := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hconst :
      ((4 : ℝ) ^ (1 / 6 : ℝ) / ((2 ^ 2 : ℕ) : ℝ)) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) +
      ((16 : ℝ) ^ (1 / 6 : ℝ) / ((2 ^ 3 : ℕ) : ℝ)) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) +
      ((64 : ℝ) ^ (1 / 6 : ℝ) / ((2 ^ 3 : ℕ) : ℝ)) *
        ∏' p : {p : Nat.Primes // (p : ℕ) % 4 = 1}, (1 - 2 / (p : ℝ) ^ 2) = trueC1 := by
    rw [h4, h16, h64, trueC1_def, eulerConst_def]
    simp only [eulerFactor_def]
    norm_num
    ring
  rw [hconst] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop ((16 : ℝ) ^ 3)] with x hx
  rw [countingFunction_one_eq_sum_progSqfCount hx]
  push_cast
  ring

/-- Asymptotic equivalence `N(x, 1) ~ trueC1 * x^(1/6)` as `x → ∞`. -/
theorem isEquivalent_countingFunction_one :
    (fun x : ℝ ↦ (countingFunction x 1 : ℝ)) ~[atTop]
      (fun x : ℝ ↦ trueC1 * x ^ (1 / 6 : ℝ)) :=
  (isEquivalent_rpow_one_sixth_iff trueC1_pos.ne').mpr theorem2_part2_one

/-- For the total count `N(x)`, `totalCountingFunction x / x^(1/6) → trueTotalConst` as
`x → ∞`. -/
theorem corollary_totalCounting :
    Tendsto (fun x : ℝ ↦ (totalCountingFunction x : ℝ) / x ^ (1 / 6 : ℝ))
      atTop (𝓝 trueTotalConst) := by
  rw [trueTotalConst_def]
  have hadd := theorem2_part2_one.add theorem2_part2_two
  refine hadd.congr fun x ↦ ?_
  rw [totalCountingFunction_eq_add]
  push_cast
  ring

/-- Asymptotic equivalence `N(x) ~ trueTotalConst * x^(1/6)` as `x → ∞`. -/
theorem isEquivalent_totalCounting :
    (fun x : ℝ ↦ (totalCountingFunction x : ℝ)) ~[atTop]
      (fun x : ℝ ↦ trueTotalConst * x ^ (1 / 6 : ℝ)) :=
  (isEquivalent_rpow_one_sixth_iff trueTotalConst_pos.ne').mpr corollary_totalCounting

/-- Refutation of the literal constant `paperC2 = (1 / 4) * eulerConst` for the normalized limit
of `countingFunction x 2 / x^(1/6)`. -/
theorem not_tendsto_countingFunction_two_paperC2 :
    ¬ Tendsto (fun x : ℝ ↦ (countingFunction x 2 : ℝ) / x ^ (1 / 6 : ℝ)) atTop (𝓝 paperC2) := by
  intro h
  have heq : paperC2 = trueC2 := tendsto_nhds_unique h theorem2_part2_two
  exact paperC2_lt_trueC2.ne heq

/-- Refutation of the literal asymptotic equivalence `N(x, 2) ~ paperC2 * x^(1/6)`. -/
theorem not_isEquivalent_countingFunction_two_paperC2 :
    ¬ ((fun x : ℝ ↦ (countingFunction x 2 : ℝ)) ~[atTop]
        (fun x : ℝ ↦ paperC2 * x ^ (1 / 6 : ℝ))) :=
  fun h ↦ not_tendsto_countingFunction_two_paperC2
    ((isEquivalent_rpow_one_sixth_iff paperC2_pos.ne').mp h)

/-- Refutation of the literal constant `paperC1` for the normalized limit of
`countingFunction x 1 / x^(1/6)`. -/
theorem not_tendsto_countingFunction_one_paperC1 :
    ¬ Tendsto (fun x : ℝ ↦ (countingFunction x 1 : ℝ) / x ^ (1 / 6 : ℝ)) atTop (𝓝 paperC1) := by
  intro h
  have heq : paperC1 = trueC1 := tendsto_nhds_unique h theorem2_part2_one
  exact paperC1_lt_trueC1.ne heq

/-- Refutation of the literal asymptotic equivalence `N(x, 1) ~ paperC1 * x^(1/6)`. -/
theorem not_isEquivalent_countingFunction_one_paperC1 :
    ¬ ((fun x : ℝ ↦ (countingFunction x 1 : ℝ)) ~[atTop]
        (fun x : ℝ ↦ paperC1 * x ^ (1 / 6 : ℝ))) :=
  fun h ↦ not_tendsto_countingFunction_one_paperC1
    ((isEquivalent_rpow_one_sixth_iff paperC1_pos.ne').mp h)

/-- Refutation of the literal constant `paperTotalConst` for the normalized limit of
`totalCountingFunction x / x^(1/6)`. -/
theorem not_tendsto_totalCounting_paperTotalConst :
    ¬ Tendsto (fun x : ℝ ↦ (totalCountingFunction x : ℝ) / x ^ (1 / 6 : ℝ))
      atTop (𝓝 paperTotalConst) := by
  intro h
  have heq : paperTotalConst = trueTotalConst := tendsto_nhds_unique h corollary_totalCounting
  exact paperTotalConst_lt_trueTotalConst.ne heq

/-- Refutation of the literal asymptotic equivalence `N(x) ~ paperTotalConst * x^(1/6)`. -/
theorem not_isEquivalent_totalCounting_paperTotalConst :
    ¬ ((fun x : ℝ ↦ (totalCountingFunction x : ℝ)) ~[atTop]
        (fun x : ℝ ↦ paperTotalConst * x ^ (1 / 6 : ℝ))) :=
  fun h ↦ not_tendsto_totalCounting_paperTotalConst
    ((isEquivalent_rpow_one_sixth_iff paperTotalConst_pos.ne').mp h)

/-! ### Joint Intended-Domain Inhabitation Witnesses across All Parameter Branches -/

/-- Joint intended-domain witness at `m = 1` (`v_2(m) = 0`, odd branch): on the canonical complex
subfield `K = simplestQuarticSubfield 1`, `IsParam 1` holds, `[K : ℚ] = 4`, `IsGalois ℚ K`,
`I(θ) = 2`, `I(K) = 2`, `D(K) = 17^3 = 4913`, and `2 * 𝓞 K` splits into two distinct primes of
inertia degree `2`. -/
theorem simplestQuartic_witness_m1 :
    let K := simplestQuarticSubfield 1
    let hroot := aeval_simplestQuarticGen 1
    let hgen := adjoin_simplestQuarticGen_eq_top 1
    IsParam 1 ∧ Module.finrank ℚ K = 4 ∧ IsGalois ℚ K ∧
      (thetaIntPrim hroot hgen).index = 2 ∧
      fieldIndex K = 2 ∧
      NumberField.discr K = 4913 ∧
      (let Pplus := Ideal.span {(2 : 𝓞 K), halfOneAddSqrtDiscInt (by decide) hroot}
       let Pminus := Ideal.span {(2 : 𝓞 K), halfOneSubSqrtDiscInt (by decide) hroot}
       Ideal.span {(2 : 𝓞 K)} = Pplus * Pminus ∧ Pplus ≠ Pminus ∧
         Pplus.IsMaximal ∧ Pminus.IsMaximal ∧
         Pplus.inertiaDeg ℤ = 2 ∧ Pminus.inertiaDeg ℤ = 2) := by
  refine ⟨isParam_one, finrank_simplestQuarticSubfield (by decide) (by decide),
    isGalois_simplestQuarticSubfield (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact theta_index_of_mod_two_eq_one isParam_one (by decide) (aeval_simplestQuarticGen 1)
      (adjoin_simplestQuarticGen_eq_top 1)
  · exact fieldIndex_eq_two_of_isParam_odd isParam_one (by decide) (aeval_simplestQuarticGen 1)
      (adjoin_simplestQuarticGen_eq_top 1)
  · rw [discr_eq_expectedDiscr isParam_one (aeval_simplestQuarticGen 1)
      (adjoin_simplestQuarticGen_eq_top 1), expectedDiscr_of_mod_two_eq_one (by decide)]
    norm_num
  · obtain ⟨hfac, hne, hmax1, hmax2, _, _, _, _, _, _, _, _, hf1, hf2⟩ :=
      theorem1_part2_odd isParam_one (by decide) (aeval_simplestQuarticGen 1)
        (adjoin_simplestQuarticGen_eq_top 1)
    exact ⟨hfac, hne, hmax1, hmax2, hf1, hf2⟩

/-- Joint intended-domain witness at `m = 2` (`v_2(m) = 1` branch): on
`K = simplestQuarticSubfield 2`, `IsParam 2` holds, `[K : ℚ] = 4`, `IsGalois ℚ K`, `I(θ) = 4`,
`I(K) = 1`, `D(K) = 2000`, and `2 * 𝓞 K = P^2` with `inertiaDeg = 2`, `ramificationIdx = 2`. -/
theorem simplestQuartic_witness_m2 :
    let K := simplestQuarticSubfield 2
    let hroot := aeval_simplestQuarticGen 2
    let hgen := adjoin_simplestQuarticGen_eq_top 2
    IsParam 2 ∧ Module.finrank ℚ K = 4 ∧ IsGalois ℚ K ∧
      (thetaIntPrim hroot hgen).index = 4 ∧
      fieldIndex K = 1 ∧
      NumberField.discr K = 2000 ∧
      (let P := Ideal.span {(2 : 𝓞 K), twoModFourPaperGenInt (by decide : 2 % 4 = 2) hroot}
       Ideal.span {(2 : 𝓞 K)} = P ^ 2 ∧ P.IsMaximal ∧
         P.inertiaDeg ℤ = 2 ∧ P.ramificationIdx ℤ = 2) := by
  refine ⟨isParam_two, finrank_simplestQuarticSubfield (by decide) (by decide),
    isGalois_simplestQuarticSubfield (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact theta_index_of_mod_four_eq_two isParam_two (by decide) (aeval_simplestQuarticGen 2)
      (adjoin_simplestQuarticGen_eq_top 2)
  · exact fieldIndex_eq_one_of_isParam_even isParam_two (by decide) (aeval_simplestQuarticGen 2)
      (adjoin_simplestQuarticGen_eq_top 2)
  · rw [discr_eq_expectedDiscr isParam_two (aeval_simplestQuarticGen 2)
      (adjoin_simplestQuarticGen_eq_top 2), expectedDiscr_of_mod_four_eq_two (by decide)]
    norm_num
  · obtain ⟨hfac, hmax, _, _, _, hinert, hram⟩ :=
      theorem1_part3_v2_eq_one isParam_two (by decide) (aeval_simplestQuarticGen 2)
        (adjoin_simplestQuarticGen_eq_top 2)
    exact ⟨hfac, hmax, hinert, hram⟩

/-- Joint intended-domain witness at `m = 4` (`v_2(m) = 2` branch): on
`K = simplestQuarticSubfield 4`, `IsParam 4` holds, `[K : ℚ] = 4`, `IsGalois ℚ K`, `I(θ) = 8`,
`I(K) = 1`, `D(K) = 2048`, and `2 * 𝓞 K = P^4` with `inertiaDeg = 1`, `ramificationIdx = 4`. -/
theorem simplestQuartic_witness_m4 :
    let K := simplestQuarticSubfield 4
    let hroot := aeval_simplestQuarticGen 4
    let hgen := adjoin_simplestQuarticGen_eq_top 4
    IsParam 4 ∧ Module.finrank ℚ K = 4 ∧ IsGalois ℚ K ∧
      (thetaIntPrim hroot hgen).index = 8 ∧
      fieldIndex K = 1 ∧
      NumberField.discr K = 2048 ∧
      (let P := Ideal.span {(2 : 𝓞 K), fourModEightEtaInt (by decide : 4 % 4 = 0) hroot}
       Ideal.span {(2 : 𝓞 K)} = P ^ 4 ∧ P.IsMaximal ∧
         P.inertiaDeg ℤ = 1 ∧ P.ramificationIdx ℤ = 4) := by
  refine ⟨isParam_four, finrank_simplestQuarticSubfield (by decide) (by decide),
    isGalois_simplestQuarticSubfield (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact theta_index_of_mod_eight_eq_four isParam_four (by decide) (aeval_simplestQuarticGen 4)
      (adjoin_simplestQuarticGen_eq_top 4)
  · exact fieldIndex_eq_one_of_isParam_even isParam_four (by decide) (aeval_simplestQuarticGen 4)
      (adjoin_simplestQuarticGen_eq_top 4)
  · rw [discr_eq_expectedDiscr isParam_four (aeval_simplestQuarticGen 4)
      (adjoin_simplestQuarticGen_eq_top 4), expectedDiscr_of_mod_eight_eq_four (by decide)]
    norm_num
  · obtain ⟨hfac, hmax, _, _, _, hinert, hram⟩ :=
      theorem1_part3_v2_eq_two isParam_four (by decide) (aeval_simplestQuarticGen 4)
        (adjoin_simplestQuarticGen_eq_top 4)
    exact ⟨hfac, hmax, hinert, hram⟩

/-- Joint intended-domain witness at `m = 8` (`v_2(m) = 3` branch): on
`K = simplestQuarticSubfield 8`, `IsParam 8` holds, `[K : ℚ] = 4`, `IsGalois ℚ K`, `I(θ) = 16`,
`I(K) = 1`, `D(K) = 8000`, and `2 * 𝓞 K = ⟨2, 1 + θ⟩^2` with `inertiaDeg = 2`,
`ramificationIdx = 2`. -/
theorem simplestQuartic_witness_m8 :
    let K := simplestQuarticSubfield 8
    let hroot := aeval_simplestQuarticGen 8
    let hgen := adjoin_simplestQuarticGen_eq_top 8
    IsParam 8 ∧ Module.finrank ℚ K = 4 ∧ IsGalois ℚ K ∧
      (thetaIntPrim hroot hgen).index = 16 ∧
      fieldIndex K = 1 ∧
      NumberField.discr K = 8000 ∧
      (let P := Ideal.span {(2 : 𝓞 K), 1 + thetaInt hroot}
       Ideal.span {(2 : 𝓞 K)} = P ^ 2 ∧ P.IsMaximal ∧
         P.inertiaDeg ℤ = 2 ∧ P.ramificationIdx ℤ = 2) := by
  refine ⟨isParam_eight, finrank_simplestQuarticSubfield (by decide) (by decide),
    isGalois_simplestQuarticSubfield (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact theta_index_of_mod_eight_eq_zero isParam_eight (by decide) (aeval_simplestQuarticGen 8)
      (adjoin_simplestQuarticGen_eq_top 8)
  · exact fieldIndex_eq_one_of_isParam_even isParam_eight (by decide) (aeval_simplestQuarticGen 8)
      (adjoin_simplestQuarticGen_eq_top 8)
  · rw [discr_eq_expectedDiscr isParam_eight (aeval_simplestQuarticGen 8)
      (adjoin_simplestQuarticGen_eq_top 8), expectedDiscr_of_mod_eight_eq_zero (by decide)]
    norm_num
  · obtain ⟨hfac, hmax, _, _, _, hinert, hram⟩ :=
      theorem1_part3_v2_eq_three isParam_eight (by decide) (aeval_simplestQuarticGen 8)
        (adjoin_simplestQuarticGen_eq_top 8)
    exact ⟨hfac, hmax, hinert, hram⟩

/-- Joint intended-domain witness at `m = 16` (`v_2(m) ≥ 4` branch): on
`K = simplestQuarticSubfield 16`, `IsParam 16` holds, `[K : ℚ] = 4`, `IsGalois ℚ K`, `I(θ) = 16`,
`I(K) = 1`, `D(K) = 314432`, and `2 * 𝓞 K = P₁^2 * P₂^2` into two distinct primes of inertia degree
`1` and ramification index `2`. -/
theorem simplestQuartic_witness_m16 :
    let K := simplestQuarticSubfield 16
    let hroot := aeval_simplestQuarticGen 16
    let hgen := adjoin_simplestQuarticGen_eq_top 16
    IsParam 16 ∧ Module.finrank ℚ K = 4 ∧ IsGalois ℚ K ∧
      (thetaIntPrim hroot hgen).index = 16 ∧
      fieldIndex K = 1 ∧
      NumberField.discr K = 314432 ∧
      (let P₁ := Ideal.span {(2 : 𝓞 K), eightDvdEtaInt (by decide : 16 % 8 = 0) hroot}
       let P₂ := Ideal.span {(2 : 𝓞 K), repairedGenV2GeFourInt (by decide : 16 % 8 = 0) hroot}
       Ideal.span {(2 : 𝓞 K)} = P₁ ^ 2 * P₂ ^ 2 ∧ P₁ ≠ P₂ ∧
         P₁.IsMaximal ∧ P₂.IsMaximal ∧
         P₁.inertiaDeg ℤ = 1 ∧ P₂.inertiaDeg ℤ = 1 ∧
         P₁.ramificationIdx ℤ = 2 ∧ P₂.ramificationIdx ℤ = 2) := by
  refine ⟨isParam_sixteen, finrank_simplestQuarticSubfield (by decide) (by decide),
    isGalois_simplestQuarticSubfield (by decide) (by decide), ?_, ?_, ?_, ?_⟩
  · exact theta_index_of_mod_eight_eq_zero isParam_sixteen (by decide)
      (aeval_simplestQuarticGen 16) (adjoin_simplestQuarticGen_eq_top 16)
  · exact fieldIndex_eq_one_of_isParam_even isParam_sixteen (by decide)
      (aeval_simplestQuarticGen 16) (adjoin_simplestQuarticGen_eq_top 16)
  · rw [discr_eq_expectedDiscr isParam_sixteen (aeval_simplestQuarticGen 16)
      (adjoin_simplestQuarticGen_eq_top 16), expectedDiscr_of_mod_eight_eq_zero (by decide)]
    norm_num
  · obtain ⟨hfac, hne, hmax1, hmax2, _, _, _, _, _, _, hin1, hin2, hr1, hr2⟩ :=
      theorem1_part3_v2_ge_four isParam_sixteen (by decide) (aeval_simplestQuarticGen 16)
        (adjoin_simplestQuarticGen_eq_top 16)
    exact ⟨hfac, hne, hmax1, hmax2, hin1, hin2, hr1, hr2⟩

end TheoremTwoAndCorollary

end Papers.arxiv_1801_02232
