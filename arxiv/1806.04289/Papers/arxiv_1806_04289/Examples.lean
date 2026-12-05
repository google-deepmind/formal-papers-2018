module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Anton
Dochtermann and Westin King, "Trees, parking functions, and standard monomials of skeleton ideals",
arXiv:1806.04289 (v4), https://arxiv.org/abs/1806.04289, Australas. J. Comb. 81(1) (2021), pp.
126–151. Original paper copyright (c) 2018–2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_1806_04289.Identities
public import Papers.arxiv_1806_04289.SkeletonFormula
public import Papers.arxiv_1806_04289.Orbits
public import Papers.arxiv_1806_04289.RootDegree
public import Papers.arxiv_1806_04289.Inversions
public import Papers.arxiv_1806_04289.BapatTheorem

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary Witnesses and Concrete Examples (`arXiv:1806.04289v4`)

This module proves the boundary witnesses documented in `README.md` (`## Formalization Notes`) and
verifies concrete examples across Sections 1–5 of Anton Dochtermann and Westin King, *Trees,
parking functions, and standard monomials of skeleton ideals* (`arXiv:1806.04289v4`,
`Parking.tex`).

## Main declarations

- `codimOneSkeletonIdeal_one_eq_bot`,
  `not_finite_standardMonomialExponents_codimOneSkeletonIdeal_one`:
  `n = 1` boundary witness showing `M_1^{(-1)} = ⊥` has infinitely many standard monomials,
  justifying the explicit `n ≥ 2` guard on Lemma 3.2, Theorem 3.7, Corollary 3.9, Theorem 3.12,
  and Corollary 3.15.
- `prop_3_6_upper_limit_witness_four`:
  `n = 4` witness for the printed summation upper limit in Proposition 3.6 (`26 ≠ 27` when stopping
  at `s = n - 1 = 3` versus `27 = 3^3` when summing through `s = n = 4`).
- `example_n4_codimOneSkeletonIdeal_generators`, `example_n4_standard_monomials`,
  `example_n4_spherical_orbit_counts`:
  concrete `n = 4` verifications of the 14 generators of `M_4^{(2)}`, standard monomial counts
  `152 = 125 + 27`, and orbit-shape breakdown `1 + 4 + 4 + 6 + 12 = 27`.
- `example_2_3_orbits_n4_k1`:
  Example 2.3 (`|stan_4^1| = 189` and `25` `S_4`-orbits).
- `example_recursion_4_2`, `example_n4_identities`, `example_n4_degree_distribution`,
  `example_n4_uprooted_trees_by_deg`, `example_n4_uprooted_trees_inversions`:
  `n = 4` verifications of Proposition 3.6, Theorem 3.7, Theorem 3.12, and Corollary 3.15
  (Equations (2) and (3)).
- `example_3_13_dfs_burning`:
  Example 3.13 (DFS-burning Algorithm 1 on `s = (2, 1, 1, 2)` and `p̂ = (1, 0, 1)` producing
  edges `{0-2, 2-3, 2-1}` and `1` surface inversion).
- `example_4_1_one_skeleton_n3`:
  Example 4.1 (`|stan_3^1| = 20 = det Q̃(K_4)`).
- `example_5_1_K5_minus_edge`:
  Example 5.1 (sink dependence of `det Q̃` on `K_5 \ e`: `99` for removing `{3, 4}` versus `135`
  for removing `{0, 1}`).

## Source correspondence

- `Parking.tex` (`arXiv:1806.04289v4`):
  - Section 1, Examples 1.2–1.3: `example_n4_codimOneSkeletonIdeal_generators`,
    `example_n4_standard_monomials`, `example_n4_spherical_orbit_counts`.
  - Section 2.1, Example 2.3: `example_2_3_orbits_n4_k1`.
  - Section 3.2, Proposition 3.6 & Theorem 3.7: `prop_3_6_upper_limit_witness_four`,
    `example_recursion_4_2`, `example_n4_uprooted_trees_by_deg`.
  - Section 3.3, Theorem 3.12 & Example 3.13: `example_n4_degree_distribution`,
    `example_n4_uprooted_trees_inversions`, `example_3_13_dfs_burning`.
  - Section 3.4, Corollary 3.15 (Equations (2)–(3)): `example_n4_identities`.
  - Section 4, Example 4.1: `example_4_1_one_skeleton_n3`.
  - Section 5.2, Example 5.1: `example_5_1_K5_minus_edge`.
-/

public section

namespace Papers.arxiv_1806_04289

open MvPolynomial

/-! ### 1. Boundary Witnesses (`n = 1` and Proposition 3.6 Upper Summation Limit) -/

/-- For `n = 1`, `Fin 1` has no proper nonempty subsets, so `codimOneSkeletonIdeal R 1 = ⊥`. -/
theorem codimOneSkeletonIdeal_one_eq_bot (R : Type*) [CommSemiring R] :
    codimOneSkeletonIdeal R 1 = ⊥ := by
  rw [codimOneSkeletonIdeal_def]
  have hemp : {σ : Finset (Fin 1) | σ.Nonempty ∧ σ ≠ Finset.univ} = ∅ := by
    ext σ
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
    intro hne
    obtain ⟨a, ha⟩ := hne
    ext b
    simp only [Finset.mem_univ, iff_true]
    exact Subsingleton.elim a b ▸ ha
  rw [hemp, Set.image_empty, Ideal.span_empty]

/-- Boundary counterexample at `n = 1`: over any nontrivial commutative semiring `R`, the set of
standard monomials of `M_1^{(-1)} = ⊥ ⊂ R[x_1]` is infinite (every power `x_1^d` is standard), so
the finite formula `(n + 1)^(n - 1) + (n - 1)^(n - 1)` of Corollary 3.9 requires `n ≥ 2`. -/
theorem not_finite_standardMonomialExponents_codimOneSkeletonIdeal_one (R : Type*)
    [CommSemiring R] [Nontrivial R] :
    ¬ (standardMonomialExponents (codimOneSkeletonIdeal R 1)).Finite := by
  rw [codimOneSkeletonIdeal_one_eq_bot]
  have huniv : standardMonomialExponents (⊥ : Ideal (MvPolynomial (Fin 1) R)) = Set.univ := by
    ext α
    simp only [mem_standardMonomialExponents_iff, Ideal.mem_bot, Set.mem_univ, iff_true]
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 1) R ↦ p.coeff α) h0
    rw [coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact one_ne_zero hc
  rw [huniv]
  intro hfin
  have hinf : (Set.univ : Set (Fin 1 →₀ ℕ)).Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ Finsupp.single (0 : Fin 1) k) ?_ (fun _ ↦ Set.mem_univ _)
    intro a b hab
    have h0 := congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) hab
    simpa using h0
  exact hinf hfin

/-- Boundary witness at `n = 4` for the printed upper limit of the summation in Proposition 3.6:
stopping at `s = n - 1 = 3` omits the `s = n = 4` term (`1`, corresponding to the unique star tree
rooted at vertex `4` of root degree `3`), giving `26 ≠ 27 = 3^3`, whereas summing through `s = 4`
gives `27 = 3^3`. -/
theorem prop_3_6_upper_limit_witness_four :
    (∑ s ∈ Finset.Icc 1 3, (4 : ℕ).choose s * takacsForestCount 3 (s - 1) = 26) ∧
      (∑ s ∈ Finset.Icc 1 4, (4 : ℕ).choose s * takacsForestCount 3 (s - 1) = 27) ∧
      (∑ s ∈ Finset.Icc 1 3,
        ((4 : ℕ).choose s : ℚ) * ((s : ℚ) - 1) * (3 : ℚ) ^ ((4 : ℤ) - s - 1) = 26) ∧
      (∑ s ∈ Finset.Icc 1 4,
        ((4 : ℕ).choose s : ℚ) * ((s : ℚ) - 1) * (3 : ℚ) ^ ((4 : ℤ) - s - 1) = 27) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · norm_num [Finset.sum_Icc_succ_top, Nat.choose]
  · norm_num [Finset.sum_Icc_succ_top, Nat.choose]

/-! ### 2. Concrete Examples in Sections 1 and 2 (Examples 1.2, 1.3, and 2.3) -/

/-- Explicit generating set of `codimOneSkeletonIdeal R 4` (`M_4^{(2)}`): the `14` monomials
`x_i^4` (`4`), `x_i^3 x_j^3` (`6`), and `x_i^2 x_j^2 x_k^2` (`4`) corresponding to all nonempty
proper subsets `σ ⊂neq Fin 4`. -/
theorem example_n4_codimOneSkeletonIdeal_generators (R : Type*) [CommSemiring R] :
    codimOneSkeletonIdeal R 4 =
      Ideal.span
        ({ (X 0 : MvPolynomial (Fin 4) R) ^ 4, X 1 ^ 4, X 2 ^ 4, X 3 ^ 4,
           X 0 ^ 3 * X 1 ^ 3, X 0 ^ 3 * X 2 ^ 3, X 0 ^ 3 * X 3 ^ 3,
           X 1 ^ 3 * X 2 ^ 3, X 1 ^ 3 * X 3 ^ 3, X 2 ^ 3 * X 3 ^ 3,
           X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2, X 0 ^ 2 * X 1 ^ 2 * X 3 ^ 2,
           X 0 ^ 2 * X 2 ^ 2 * X 3 ^ 2, X 1 ^ 2 * X 2 ^ 2 * X 3 ^ 2 } :
          Set (MvPolynomial (Fin 4) R)) := by
  rw [codimOneSkeletonIdeal_def]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, ⟨hne, huniv⟩, rfl⟩
    rw [parkingGeneratorMonomial_def]
    have hcases :
        σ ∈ ({ {0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
          {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3} } : Finset (Finset (Fin 4))) := by
      revert σ hne huniv
      decide
    rcases Finset.mem_insert.mp hcases with rfl | h
    · left; simp
    · rcases Finset.mem_insert.mp h with rfl | h
      · right; left; simp
      · rcases Finset.mem_insert.mp h with rfl | h
        · right; right; left; simp
        · rcases Finset.mem_insert.mp h with rfl | h
          · right; right; right; left; simp
          · rcases Finset.mem_insert.mp h with rfl | h
            · right; right; right; right; left; simp
            · rcases Finset.mem_insert.mp h with rfl | h
              · right; right; right; right; right; left; simp
              · rcases Finset.mem_insert.mp h with rfl | h
                · right; right; right; right; right; right; left; simp
                · rcases Finset.mem_insert.mp h with rfl | h
                  · right; right; right; right; right; right; right; left; simp
                  · rcases Finset.mem_insert.mp h with rfl | h
                    · right; right; right; right; right; right; right; right; left; simp
                    · rcases Finset.mem_insert.mp h with rfl | h
                      · right; right; right; right; right; right; right; right; right; left; simp
                      · rcases Finset.mem_insert.mp h with rfl | h
                        · right; right; right; right; right; right; right; right; right; right
                          left
                          simp [Finset.prod_insert, mul_assoc]
                        · rcases Finset.mem_insert.mp h with rfl | h
                          · right; right; right; right; right; right; right; right; right; right
                            right; left
                            simp [Finset.prod_insert, mul_assoc]
                          · rcases Finset.mem_insert.mp h with rfl | h
                            · right; right; right; right; right; right; right; right; right; right
                              right; right; left
                              simp [Finset.prod_insert, mul_assoc]
                            · obtain rfl : σ = {1, 2, 3} := Finset.mem_singleton.mp h
                              right; right; right; right; right; right; right; right; right; right
                              right; right; right
                              simp [Finset.prod_insert, mul_assoc]
  · intro hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact ⟨{0}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{1}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{2}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{3}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{0, 1}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{0, 2}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{0, 3}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{1, 2}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{1, 3}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{2, 3}, by decide, by simp [parkingGeneratorMonomial_def]⟩
    · exact ⟨{0, 1, 2}, by decide,
        by simp [parkingGeneratorMonomial_def, Finset.prod_insert, mul_assoc]⟩
    · exact ⟨{0, 1, 3}, by decide,
        by simp [parkingGeneratorMonomial_def, Finset.prod_insert, mul_assoc]⟩
    · exact ⟨{0, 2, 3}, by decide,
        by simp [parkingGeneratorMonomial_def, Finset.prod_insert, mul_assoc]⟩
    · exact ⟨{1, 2, 3}, by decide,
        by simp [parkingGeneratorMonomial_def, Finset.prod_insert, mul_assoc]⟩

/-- Concrete `n = 4` standard monomial counts: `M_4^{(2)}` has `5^3 + 3^3 = 152` standard
monomials over any field `K`, comprising `125` parking functions and `27` spherical parking
functions (`∂(stan_4^2)`). -/
theorem example_n4_standard_monomials (K : Type*) [Field K] :
    Module.finrank K (MvPolynomial (Fin 4) K ⧸ codimOneSkeletonIdeal K 4) = 152 ∧
      Module.finrank K (MvPolynomial (Fin 4) K ⧸ parkingFunctionIdeal K 4) = 125 ∧
      (sphericalParkingFunctions 4).card = 27 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [finrank_quotient_codimOneSkeletonIdeal (by omega)]
    norm_num
  · rw [finrank_quotient_parkingFunctionIdeal (by omega)]
    norm_num
  · rw [card_sphericalParkingFunctions (by omega)]
    norm_num

/-- **Example 2.3**: for `n = 4` and `k = 1`, `stan_4^1` has `189` elements and `25` `S_4`-orbits
under variable permutation. -/
theorem example_2_3_orbits_n4_k1 (R : Type*) [CommSemiring R] [Nontrivial R] :
    Nat.card (standardMonomialExponents (skeletonParkingIdeal R 4 1)) = 189 ∧
      Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin 4))
        (standardMonomialExponents (skeletonParkingIdeal R 4 1))) = 25 := by
  refine ⟨?_, ?_⟩
  · rw [natCard_standardMonomialExponents_skeletonParkingIdeal (by omega) (by omega)]
    decide
  · rw [natCard_orbitQuotient_standardMonomials_skeletonParkingIdeal (by omega)]
    decide

/-! ### 3. Concrete Section 3 Verifications (`n = 4`, Example 3.13, Equations (2)–(3)) -/

/-- Concrete `n = 4` orbit-shape breakdown of the `27` elements of `∂(stan_4^2)`: sorted profiles
`1111 × 1`, `1112 × 4`, `1113 × 4`, `1122 × 6`, `1123 × 12` (`1 + 4 + 4 + 6 + 12 = 27`). -/
theorem example_n4_spherical_orbit_counts :
    ((sphericalParkingFunctions 4).filter fun x ↦
        (fun i ↦ x (Tuple.sort x i)) = ![1, 1, 1, 1]).card = 1 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦
        (fun i ↦ x (Tuple.sort x i)) = ![1, 1, 1, 2]).card = 4 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦
        (fun i ↦ x (Tuple.sort x i)) = ![1, 1, 1, 3]).card = 4 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦
        (fun i ↦ x (Tuple.sort x i)) = ![1, 1, 2, 2]).card = 6 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦
        (fun i ↦ x (Tuple.sort x i)) = ![1, 1, 2, 3]).card = 12 := by
  classical
  have hsorted_iff : ∀ (c₃ c₂ : ℕ) (x : Fin 4 → Fin 4),
      x ∈ sphericalParkingFunctions 4 →
      ((Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card = c₃ ∧
        (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2).card = c₂) →
      (fun i ↦ x (Tuple.sort x i)) =
        fun i : Fin 4 ↦
          if i.1 < 4 - (c₃ + c₂) then ⟨1, by omega⟩
          else if i.1 < 4 - c₃ then ⟨2, by omega⟩
          else ⟨3, by omega⟩ := by
    rintro c₃ c₂ x hx ⟨hc₃, hc₂⟩
    have hx' := mem_sphericalParkingFunctions.mp hx
    let s : Fin 4 → Fin 4 := fun i ↦ x (Tuple.sort x i)
    have hs_mono : Monotone s := Tuple.monotone_sort x
    have hcnt_s : ∀ v : ℕ, (Finset.univ.filter fun i : Fin 4 ↦ (s i).1 = v).card =
        (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = v).card := fun v ↦
      Finset.card_bij (fun i _ ↦ Tuple.sort x i)
        (fun i hi ↦ by simpa [s] using hi)
        (fun _ _ _ _ h ↦ (Tuple.sort x).injective h)
        (fun a ha ↦ ⟨(Tuple.sort x).symm a, by simpa [s] using ha, by simp⟩)
    have hs1 : ∀ i : Fin 4, 1 ≤ (s i).1 := fun i ↦ hx'.1 (Tuple.sort x i)
    have hcnt3 : (Finset.univ.filter fun i : Fin 4 ↦ (s i).1 = 3).card = c₃ :=
      (hcnt_s 3).trans hc₃
    have hcnt2 : (Finset.univ.filter fun i : Fin 4 ↦ (s i).1 = 2).card = c₂ :=
      (hcnt_s 2).trans hc₂
    have hge_3 : ∀ j : Fin 4, (s j).1 = 3 ↔ 4 - c₃ ≤ j.1 := by
      intro j
      constructor
      · intro hj
        have hsub : Finset.Ici j ⊆ Finset.univ.filter fun q : Fin 4 ↦ (s q).1 = 3 := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hle : (s j).1 ≤ (s q).1 := hs_mono (Finset.mem_Ici.mp hq)
          have hlt := (s q).2
          omega
        have hcard := Finset.card_le_card hsub
        rw [hcnt3, Fin.card_Ici] at hcard
        omega
      · intro hj
        by_contra hne
        have hlt : (s j).1 < 3 := by have := (s j).2; omega
        have hsub : (Finset.univ.filter fun q : Fin 4 ↦ (s q).1 = 3) ⊆ Finset.Ioi j := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rw [Finset.mem_Ioi]
          by_contra hnot
          have := hs_mono (not_lt.mp hnot)
          omega
        have hcard := Finset.card_le_card hsub
        rw [hcnt3, Fin.card_Ioi] at hcard
        omega
    have hge_2 : ∀ j : Fin 4, 2 ≤ (s j).1 ↔ 4 - (c₃ + c₂) ≤ j.1 := by
      intro j
      have hcnt23 : (Finset.univ.filter fun q : Fin 4 ↦ 2 ≤ (s q).1).card = c₃ + c₂ := by
        have hdisj : Disjoint (Finset.univ.filter fun q : Fin 4 ↦ (s q).1 = 3)
            (Finset.univ.filter fun q : Fin 4 ↦ (s q).1 = 2) :=
          Finset.disjoint_left.mpr fun q h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
        have hun : Finset.univ.filter (fun q : Fin 4 ↦ 2 ≤ (s q).1) =
            (Finset.univ.filter fun q : Fin 4 ↦ (s q).1 = 3) ∪
              (Finset.univ.filter fun q : Fin 4 ↦ (s q).1 = 2) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          have := (s q).2
          omega
        rw [hun, Finset.card_union_of_disjoint hdisj, hcnt3, hcnt2]
      constructor
      · intro hj
        have hsub : Finset.Ici j ⊆ Finset.univ.filter fun q : Fin 4 ↦ 2 ≤ (s q).1 := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hj.trans (hs_mono (Finset.mem_Ici.mp hq))
        have hcard := Finset.card_le_card hsub
        rw [hcnt23, Fin.card_Ici] at hcard
        omega
      · intro hj
        by_contra hlt
        push Not at hlt
        have hsub : (Finset.univ.filter fun q : Fin 4 ↦ 2 ≤ (s q).1) ⊆ Finset.Ioi j := by
          intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rw [Finset.mem_Ioi]
          by_contra hnot
          have := hs_mono (not_lt.mp hnot)
          omega
        have hcard := Finset.card_le_card hsub
        rw [hcnt23, Fin.card_Ioi] at hcard
        omega
    funext i
    apply Fin.ext
    have h1 := hs1 i
    have h2 := (s i).2
    have h3 := hge_3 i
    have h23 := hge_2 i
    change (s i).1 = (if i.1 < 4 - (c₃ + c₂) then (⟨1, by omega⟩ : Fin 4)
      else if i.1 < 4 - c₃ then ⟨2, by omega⟩ else ⟨3, by omega⟩).1
    by_cases hlt1 : i.1 < 4 - (c₃ + c₂)
    · rw [ite_eq_left hlt1]; change (s i).1 = 1; omega
    · rw [ite_eq_right hlt1]
      by_cases hlt2 : i.1 < 4 - c₃
      · rw [ite_eq_left hlt2]; change (s i).1 = 2; omega
      · rw [ite_eq_right hlt2]; change (s i).1 = 3; omega
  have hcard_orbit : ∀ (k : Fin 2 → Fin 3) (v : Fin 4 → Fin 4),
      k ∈ subdiagonalCountTuples 2 →
      v = (fun i : Fin 4 ↦
        if i.1 < 4 - ((k 0).1 + (k 1).1) then ⟨1, by omega⟩
        else if i.1 < 4 - (k 0).1 then ⟨2, by omega⟩
        else ⟨3, by omega⟩) →
      ((sphericalParkingFunctions 4).filter fun x ↦ (fun i ↦ x (Tuple.sort x i)) = v).card =
        fallingChooseProduct 4 k := by
    intro k v hk hv
    rw [← card_filter_multiplicity_eq (n := 4) (by omega) k hk]
    congr 1
    ext x
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hx
    constructor
    · intro hs
      have hcnt_s : ∀ w : ℕ, (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = w).card =
          (Finset.univ.filter fun i : Fin 4 ↦ (v i).1 = w).card := fun w ↦ by
        rw [← hs]
        exact Finset.card_bij (fun a _ ↦ (Tuple.sort x).symm a)
          (fun a ha ↦ by simpa using ha)
          (fun _ _ _ _ h ↦ (Tuple.sort x).symm.injective h)
          (fun i hi ↦ ⟨Tuple.sort x i, by simpa using hi, by simp⟩)
      have hbd := sum_le_of_isSubdiagonalCountTuple (mem_subdiagonalCountTuples.mp hk)
      rw [Fin.sum_univ_two] at hbd
      intro i
      fin_cases i
      · change (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card = (k 0).1
        rw [hcnt_s 3, hv]
        have hf : (Finset.univ.filter fun j : Fin 4 ↦
            (if j.1 < 4 - ((k 0).1 + (k 1).1) then (⟨1, by omega⟩ : Fin 4)
             else if j.1 < 4 - (k 0).1 then ⟨2, by omega⟩ else ⟨3, by omega⟩).1 = 3) =
            Finset.univ.filter fun j : Fin 4 ↦ 4 - (k 0).1 ≤ j.1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : j.1 < 4 - ((k 0).1 + (k 1).1)
          · rw [ite_eq_left h1]; change 1 = 3 ↔ _; omega
          · rw [ite_eq_right h1]
            by_cases h2 : j.1 < 4 - (k 0).1
            · rw [ite_eq_left h2]; change 2 = 3 ↔ _; omega
            · rw [ite_eq_right h2]; change 3 = 3 ↔ _; omega
        rw [hf]
        have hbij : (Finset.univ.filter fun j : Fin 4 ↦ 4 - (k 0).1 ≤ j.1).card =
            (Finset.range (k 0).1).card :=
          Finset.card_bij (fun j _ ↦ j.1 - (4 - (k 0).1))
            (fun j hj ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_filter.mp hj).2; omega))
            (fun _ ha _ hb hab ↦ Fin.ext (by
              have := (Finset.mem_filter.mp ha).2
              have := (Finset.mem_filter.mp hb).2
              omega))
            (fun m hm ↦ ⟨⟨4 - (k 0).1 + m, by have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change 4 - (k 0).1 ≤ 4 - (k 0).1 + m; omega⟩,
              by simp⟩)
        rw [hbij, Finset.card_range]
      · change (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2).card = (k 1).1
        rw [hcnt_s 2, hv]
        have hf : (Finset.univ.filter fun j : Fin 4 ↦
            (if j.1 < 4 - ((k 0).1 + (k 1).1) then (⟨1, by omega⟩ : Fin 4)
             else if j.1 < 4 - (k 0).1 then ⟨2, by omega⟩ else ⟨3, by omega⟩).1 = 2) =
            Finset.univ.filter fun j : Fin 4 ↦
              4 - ((k 0).1 + (k 1).1) ≤ j.1 ∧ j.1 < 4 - (k 0).1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : j.1 < 4 - ((k 0).1 + (k 1).1)
          · rw [ite_eq_left h1]; change 1 = 2 ↔ _; omega
          · rw [ite_eq_right h1]
            by_cases h2 : j.1 < 4 - (k 0).1
            · rw [ite_eq_left h2]; change 2 = 2 ↔ _; omega
            · rw [ite_eq_right h2]; change 3 = 2 ↔ _; omega
        rw [hf]
        have hbij : (Finset.univ.filter fun j : Fin 4 ↦
            4 - ((k 0).1 + (k 1).1) ≤ j.1 ∧ j.1 < 4 - (k 0).1).card =
            (Finset.range (k 1).1).card :=
          Finset.card_bij (fun j _ ↦ j.1 - (4 - ((k 0).1 + (k 1).1)))
            (fun j hj ↦ Finset.mem_range.mpr (by
              have := (Finset.mem_filter.mp hj).2; omega))
            (fun _ ha _ hb hab ↦ Fin.ext (by
              have := (Finset.mem_filter.mp ha).2
              have := (Finset.mem_filter.mp hb).2
              omega))
            (fun m hm ↦ ⟨⟨4 - ((k 0).1 + (k 1).1) + m, by
                have := Finset.mem_range.mp hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hm' := Finset.mem_range.mp hm
                change 4 - ((k 0).1 + (k 1).1) ≤ 4 - ((k 0).1 + (k 1).1) + m ∧
                  4 - ((k 0).1 + (k 1).1) + m < 4 - (k 0).1; omega⟩,
              by simp⟩)
        rw [hbij, Finset.card_range]
    · intro hmult
      rw [hv]
      exact hsorted_iff (k 0).1 (k 1).1 x hx ⟨hmult 0, hmult 1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcard_orbit ![0, 0] ![1, 1, 1, 1] (by decide) (by decide)]
    decide
  · rw [hcard_orbit ![0, 1] ![1, 1, 1, 2] (by decide) (by decide)]
    decide
  · rw [hcard_orbit ![1, 0] ![1, 1, 1, 3] (by decide) (by decide)]
    decide
  · rw [hcard_orbit ![0, 2] ![1, 1, 2, 2] (by decide) (by decide)]
    decide
  · rw [hcard_orbit ![1, 1] ![1, 1, 2, 3] (by decide) (by decide)]
    decide

/-- Concrete `n = 4, s = 2` recursion evaluation:
`F(4, 2) = F(3, 1) + 2 F(3, 2) + F(3, 3) = 8`. -/
theorem example_recursion_4_2 :
    sphericalRaisedCount 4 2 =
        sphericalRaisedCount 3 1 + 2 * sphericalRaisedCount 3 2 + sphericalRaisedCount 3 3 ∧
      sphericalRaisedCount 4 2 = 8 := by
  have h42 := sphericalRaisedCount_eq_takacsForestCount 4 (by omega) 2 (by omega)
  have h31 := sphericalRaisedCount_eq_takacsForestCount 3 (by omega) 1 (by omega)
  have h32 := sphericalRaisedCount_eq_takacsForestCount 3 (by omega) 2 (by omega)
  have h33 := sphericalRaisedCount_eq_takacsForestCount 3 (by omega) 3 (by omega)
  rw [h42, h31, h32, h33]
  simp [takacsForestCount_def]

/-- Concrete `n = 4` identities illustration (Corollary 3.15, Equations (2) and (3)): there are
`C_3 = 5` subdiagonal count tuples of length `2`, and both the falling-binomial sum
(`1 + 4 + 6 + 4 + 12 = 27`) and the Benjamin–Juhnke sum (`6 + 6 + 3 + 6 + 6 = 27`) equal
`3^3 = 27`. -/
theorem example_n4_identities :
    (subdiagonalCountTuples 2).card = 5 ∧
      ∑ k ∈ subdiagonalCountTuples 2, fallingChooseProduct 4 k = 27 ∧
      ∑ k ∈ subdiagonalCountTuples 2, benjaminJuhnkeTerm 4 k = 27 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_subdiagonalCountTuples, catalan_eq_centralBinom_div]
    decide
  · rw [sum_fallingChooseProduct_eq_pow (n := 4) (by omega)]
    norm_num
  · rw [sum_benjaminJuhnke_eq_pow (n := 4) (by omega)]
    norm_num

/-- Degree distribution `27 = 12 + 10 + 4 + 1` of the `27` spherical parking functions of length
`4` (degrees `7, 6, 5, 4`, corresponding to `k = 0, 1, 2, 3` surface inversions). -/
theorem example_n4_degree_distribution :
    ((sphericalParkingFunctions 4).filter fun x ↦ sphericalDegree x = 7).card = 12 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦ sphericalDegree x = 6).card = 10 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦ sphericalDegree x = 5).card = 4 ∧
      ((sphericalParkingFunctions 4).filter fun x ↦ sphericalDegree x = 4).card = 1 := by
  classical
  have hdeg_eq : ∀ d : ℕ,
      ((sphericalParkingFunctions 4).filter fun x ↦ sphericalDegree x = d).card =
        ∑ k ∈ (subdiagonalCountTuples 2).filter (fun k ↦ 4 + 2 * (k 0).1 + (k 1).1 = d),
          fallingChooseProduct 4 k := by
    intro d
    have hdeg_formula : ∀ x ∈ sphericalParkingFunctions 4,
        sphericalDegree x =
          4 + 2 * (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card +
            (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2).card := by
      intro x hx
      have hx1 := (mem_sphericalParkingFunctions.mp hx).1
      rw [sphericalDegree_def, Fin.sum_univ_four]
      have hfilt : ∀ v : ℕ,
          (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = v).card =
            (if (x 0).1 = v then 1 else 0) + (if (x 1).1 = v then 1 else 0) +
              (if (x 2).1 = v then 1 else 0) + (if (x 3).1 = v then 1 else 0) := fun v ↦ by
        rw [Finset.card_filter, Fin.sum_univ_four]
      rw [hfilt 3, hfilt 2]
      have h0l := (x 0).2; have h1l := (x 1).2; have h2l := (x 2).2; have h3l := (x 3).2
      have h0g := hx1 0; have h1g := hx1 1; have h2g := hx1 2; have h3g := hx1 3
      split_ifs <;> omega
    have hpart :
        ((sphericalParkingFunctions 4).filter fun x ↦ sphericalDegree x = d) =
          ((subdiagonalCountTuples 2).filter fun k ↦ 4 + 2 * (k 0).1 + (k 1).1 = d).biUnion
            fun k ↦
              (sphericalParkingFunctions 4).filter fun x ↦
                ∀ i : Fin 2, (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 4 - 1 - i.1).card =
                  (k i).1 := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hx, hd⟩
        have hx' := (isSphericalParkingFunction_iff_card (by omega : 2 ≤ 4) x).mp
          (mem_sphericalParkingFunctions.mp hx)
        have hc3 : (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card ≤ 1 := by
          have h := hx'.2 2 (by omega) (by omega)
          have hsub : (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3) ⊆
              Finset.univ.filter fun a : Fin 4 ↦ 4 - 2 + 1 ≤ (x a).1 := by
            intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; omega
          have := (Finset.card_le_card hsub).trans_lt h; omega
        have hc23 : (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card +
            (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2).card ≤ 2 := by
          have h := hx'.2 3 (by omega) (by omega)
          have hdisj : Disjoint (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3)
              (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2) :=
            Finset.disjoint_left.mpr fun a h1 h2 ↦ by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
          have hsub : (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3) ∪
              (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2) ⊆
              Finset.univ.filter fun a : Fin 4 ↦ 4 - 3 + 1 ≤ (x a).1 := by
            intro a ha
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
            omega
          have := (Finset.card_le_card hsub).trans_lt h
          rw [Finset.card_union_of_disjoint hdisj] at this; omega
        let k : Fin 2 → Fin 3 := fun i ↦
          ⟨(Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 4 - 1 - i.1).card, by
            fin_cases i
            · change (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card < 3; omega
            · change (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2).card < 3; omega⟩
        have hk_mem : k ∈ subdiagonalCountTuples 2 := by
          rw [mem_subdiagonalCountTuples]
          intro r
          fin_cases r
          · have h0 : Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 0) = {0} := by decide
            change ∑ i ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 0), (k i).1 ≤ 0 + 1
            rw [h0, Finset.sum_singleton]; exact hc3
          · have h1 : Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 1) = Finset.univ := by decide
            change ∑ i ∈ Finset.univ.filter (fun j : Fin 2 ↦ j ≤ 1), (k i).1 ≤ 1 + 1
            rw [h1, Fin.sum_univ_two]; exact hc23
        refine ⟨k, ⟨hk_mem, ?_⟩, hx, fun _ ↦ rfl⟩
        rw [← hd, hdeg_formula x hx]
        rfl
      · rintro ⟨k, ⟨_, hkd⟩, hx, hmult⟩
        refine ⟨hx, ?_⟩
        rw [hdeg_formula x hx, ← hkd]
        have h0 : (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 3).card = (k 0).1 := hmult 0
        have h1 : (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 2).card = (k 1).1 := hmult 1
        omega
    have hdisj :
        Set.PairwiseDisjoint
          (((subdiagonalCountTuples 2).filter fun k ↦ 4 + 2 * (k 0).1 + (k 1).1 = d) :
            Set (Fin 2 → Fin 3))
          (fun k ↦ (sphericalParkingFunctions 4).filter fun x ↦
            ∀ i : Fin 2, (Finset.univ.filter fun a : Fin 4 ↦ (x a).1 = 4 - 1 - i.1).card =
              (k i).1) := by
      intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun x h1 h2 ↦
        hne (funext fun i ↦
          Fin.ext (((Finset.mem_filter.mp h1).2 i).symm.trans ((Finset.mem_filter.mp h2).2 i)))
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun k hk ↦
      card_filter_multiplicity_eq (n := 4) (by omega) k (Finset.mem_filter.mp hk).1
  rw [hdeg_eq 7, hdeg_eq 6, hdeg_eq 5, hdeg_eq 4]
  decide

/-- Root-degree distribution `18 + 8 + 1 = 27` of uprooted trees on `Fin 4` for root degrees
`1, 2, 3` (Proposition 3.6 and Theorem 3.7). -/
theorem example_n4_uprooted_trees_by_deg :
    Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = 1} = 18 ∧
      Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = 2} = 8 ∧
      Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        IsUprootedTree p.1 p.2 ∧ (p.1.neighborSet p.2).ncard = 3} = 1 ∧
      Nat.card {p : SimpleGraph (Fin 4) × Fin 4 // IsUprootedTree p.1 p.2} = 27 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [natCard_uprootedTrees_rootDegree (by omega)]
    decide
  · rw [natCard_uprootedTrees_rootDegree (by omega)]
    decide
  · rw [natCard_uprootedTrees_rootDegree (by omega)]
    decide
  · rw [natCard_uprootedTrees (by omega)]
    norm_num

/-- Surface-inversion distribution `12 + 10 + 4 + 1 = 27` of uprooted trees on `Fin 4` for `0, 1,
2, 3` surface inversions, deduced immediately from Theorem 3.12 and
`example_n4_degree_distribution`. -/
theorem example_n4_uprooted_trees_inversions :
    Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        ∃ h : IsUprootedTree p.1 p.2, surfaceInversionCount h.1 p.2 = 0} = 12 ∧
      Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        ∃ h : IsUprootedTree p.1 p.2, surfaceInversionCount h.1 p.2 = 1} = 10 ∧
      Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        ∃ h : IsUprootedTree p.1 p.2, surfaceInversionCount h.1 p.2 = 2} = 4 ∧
      Nat.card {p : SimpleGraph (Fin 4) × Fin 4 //
        ∃ h : IsUprootedTree p.1 p.2, surfaceInversionCount h.1 p.2 = 3} = 1 := by
  have hd := example_n4_degree_distribution
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions (n := 4) (k := 0)
      (by omega) (by decide)]
    exact hd.1
  · rw [← card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions (n := 4) (k := 1)
      (by omega) (by decide)]
    exact hd.2.1
  · rw [← card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions (n := 4) (k := 2)
      (by omega) (by decide)]
    exact hd.2.2.1
  · rw [← card_sphericalParkingFunctions_degree_sub_eq_surfaceInversions (n := 4) (k := 3)
      (by omega) (by decide)]
    exact hd.2.2.2

/-- **Example 3.13 (DFS burning on `s = (2, 1, 1, 2)`)**: for `s = ![2, 1, 1, 2] ∈ ∂(stan_4^2)`,
dropping the last `1` (at 0-based index `2`, i.e. 1-based position `i = 3`) and subtracting `1`
gives `p̂ = ![1, 0, 1]`; Algorithm 1 (`dfsBurnEdges ![1, 0, 1]`) produces the spanning tree on
`Fin 4` with edge set `{s(0, 2), s(2, 3), s(2, 1)}`, and the resulting uprooted tree under
`sphericalDfsUprootedEquiv` has `surfaceInversionCount = 1`. -/
theorem example_3_13_dfs_burning :
    dfsBurnEdges (![1, 0, 1] : Fin 3 → ℕ) = {s(0, 2), s(2, 3), s(2, 1)} ∧
      ∃ hs : (![2, 1, 1, 2] : Fin 4 → Fin 4) ∈ sphericalParkingFunctions 4,
        sphericalDegree (![2, 1, 1, 2] : Fin 4 → Fin 4) = 6 ∧
        surfaceInversionCount
          (sphericalDfsUprootedEquiv (by omega : 1 ≤ 3) ⟨![2, 1, 1, 2], hs⟩).2.1
          (sphericalDfsUprootedEquiv (by omega : 1 ≤ 3) ⟨![2, 1, 1, 2], hs⟩).1.2 = 1 := by
  refine ⟨by decide, ?_⟩
  have hs : (![2, 1, 1, 2] : Fin 4 → Fin 4) ∈ sphericalParkingFunctions 4 := by
    rw [mem_sphericalParkingFunctions, isSphericalParkingFunction_iff_card (by omega)]
    refine ⟨by decide, fun r hr1 hr3 ↦ ?_⟩
    have hcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  refine ⟨hs, by decide, ?_⟩
  have hsum := sphericalDfsUprootedEquiv_degree_add_inversions (by omega : 1 ≤ 3)
    ⟨![2, 1, 1, 2], hs⟩
  have hdeg : sphericalDegree (![2, 1, 1, 2] : Fin 4 → Fin 4) = 6 := by decide
  have hch : (3 + 1 : ℕ).choose 2 + 1 = 7 := by decide
  dsimp only at hsum
  rw [hdeg, hch] at hsum
  omega

/-! ### 4. Concrete Section 4 and Section 5 Examples (Examples 4.1 and 5.1) -/

/-- **Example 4.1**: for `n = 3`, `M_3^{(1)}` has `20` standard monomials (`16 + 4`), matching
`dim_K (S / M_3^{(1)}) = 20` and `det Q̃(K_4) = 20`. -/
theorem example_4_1_one_skeleton_n3 (K : Type*) [Field K] :
    Nat.card (standardMonomialExponents (skeletonParkingIdeal K 3 1)) = 20 ∧
      Module.finrank K (MvPolynomial (Fin 3) K ⧸ skeletonParkingIdeal K 3 1) = 20 ∧
      (reducedSignlessLapMatrix (⊤ : SimpleGraph (Fin 4)) ℤ 0).det = 20 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [natCard_standardMonomialExponents_oneSkeleton K (by omega)]
    norm_num
  · rw [finrank_quotient_oneSkeleton K (by omega)]
    norm_num
  · rw [det_reducedSignlessLapMatrix_top ℤ (by omega)]
    norm_num

/-- **Example 5.1 (sink dependence of `det Q̃` on `K_5 \ e`)**: removing edge `{3, 4}` from `K_5`
with sink `0` gives `det Q̃_H = 99`, whereas removing edge `{0, 1}` from `K_5` with sink `0` gives
`det Q̃_{H'} = 135`. -/
theorem example_5_1_K5_minus_edge :
    let H : SimpleGraph (Fin 5) :=
      { Adj := fun u v ↦ u ≠ v ∧ s(u, v) ≠ s((3 : Fin 5), 4)
        symm := ⟨fun _ _ ⟨hne, hne'⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    let H' : SimpleGraph (Fin 5) :=
      { Adj := fun u v ↦ u ≠ v ∧ s(u, v) ≠ s((0 : Fin 5), 1)
        symm := ⟨fun _ _ ⟨hne, hne'⟩ ↦ ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
    (reducedSignlessLapMatrix H ℤ 0).det = 99 ∧
      (reducedSignlessLapMatrix H' ℤ 0).det = 135 := by
  intro H H'
  have hH_mat : reducedSignlessLapMatrixFin H ℤ =
      Matrix.of ![![4, 1, 1, 1], ![1, 4, 1, 1], ![1, 1, 3, 0], ![1, 1, 0, 3]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [reducedSignlessLapMatrixFin_apply, SimpleGraph.signlessLapMatrix_def,
        Matrix.add_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply,
        Matrix.of_apply, SimpleGraph.degree, SimpleGraph.neighborFinset, H] <;> decide
  have hH'_mat : reducedSignlessLapMatrixFin H' ℤ =
      Matrix.of ![![3, 1, 1, 1], ![1, 4, 1, 1], ![1, 1, 4, 1], ![1, 1, 1, 4]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [reducedSignlessLapMatrixFin_apply, SimpleGraph.signlessLapMatrix_def,
        Matrix.add_apply, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, Matrix.diagonal_apply,
        Matrix.of_apply, SimpleGraph.degree, SimpleGraph.neighborFinset, H'] <;> decide
  rw [det_reducedSignlessLapMatrix_zero_eq_fin, det_reducedSignlessLapMatrix_zero_eq_fin,
    hH_mat, hH'_mat]
  constructor
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three]
    decide

end Papers.arxiv_1806_04289
